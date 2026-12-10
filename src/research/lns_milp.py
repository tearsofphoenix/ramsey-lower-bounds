#!/usr/bin/env python3
"""lns_milp.py — Exact HiGHS LNS-MILP Minimum Hitting Set solver for .tmpls files."""
import sys, time, argparse
import numpy as np
from scipy.sparse import csc_matrix, csr_matrix
from scipy.optimize import milp, LinearConstraint, Bounds


def load_tmpls(path):
    with open(path) as f:
        N, T, K = map(int, f.readline().split())
        tmpls = np.array([list(map(int, f.readline().split())) for _ in range(K)], dtype=np.int32)
    # Build all M = K * N hyperedges as (M, T) vertex array
    shifts = np.arange(N, dtype=np.int32)[None, :, None]
    edges = (tmpls[:, None, :] + shifts) % N
    edges = edges.reshape(-1, T)  # (M, T)
    return N, T, K, edges


def save_del(path, D_set):
    arr = sorted(D_set)
    with open(path + ".tmp", "w") as f:
        f.write(",".join(map(str, arr)) + "\n")
    import os
    os.replace(path + ".tmp", path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("tmpls")
    ap.add_argument("init_del")
    ap.add_argument("out_del")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--time", type=float, default=180.0)
    ap.add_argument("--rmin", type=int, default=18)
    ap.add_argument("--rmax", type=int, default=38)
    ap.add_argument("--subtime", type=float, default=4.0)
    args = ap.parse_args()

    rng = np.random.default_rng(args.seed)
    t0 = time.time()
    N, T, K, edges = load_tmpls(args.tmpls)
    M = edges.shape[0]

    # Build sparse incidence matrix H (M x N) in CSR for instant row-sum & slicing
    rows = np.repeat(np.arange(M, dtype=np.int32), T)
    cols = edges.ravel()
    data = np.ones(M * T, dtype=np.int8)
    H = csr_matrix((data, (rows, cols)), shape=(M, N))

    with open(args.init_del) as f:
        D = set(int(x) for x in f.read().replace(",", " ").split() if x.strip())

    # Verify init
    x0 = np.zeros(N, dtype=np.int32)
    x0[list(D)] = 1
    unhit0 = int(np.sum((H @ x0) == 0))
    print(f"START N={N} T={T} M={M} |D|={len(D)} (n_keep={N-len(D)}) unhit={unhit0} ({time.time()-t0:.2f}s)", flush=True)
    if unhit0 != 0:
        sys.exit("Init not valid!")

    best_k = len(D)
    save_del(args.out_del, D)

    # Precompute vertex-to-vertex co-occurrence or simple cyclic ordering for clustered destroy
    it = 0
    while time.time() - t0 < args.time:
        it += 1
        D_arr = np.array(sorted(D), dtype=np.int32)
        k_cur = len(D_arr)
        r = int(rng.integers(args.rmin, min(args.rmax, k_cur) + 1))

        # Choose r vertices of D to unfix:
        # 50% random subset, 35% cyclic window in Z_N, 15% random + greedy high-overlap
        mode = it % 10
        if mode < 5:
            unfix = set(rng.choice(D_arr, size=r, replace=False).tolist())
        elif mode < 8:
            # Cyclic contiguous slice of D_arr
            start = int(rng.integers(0, k_cur))
            idx = [(start + j) % k_cur for j in range(r)]
            unfix = set(D_arr[idx].tolist())
        else:
            # Strided arithmetic progression subset of D_arr (respects Z_N structure!)
            step = int(rng.integers(2, 11))
            start = int(rng.integers(0, k_cur))
            idx = []
            cur = start
            seen_i = set()
            while len(idx) < r:
                while cur in seen_i:
                    cur = (cur + 1) % k_cur
                seen_i.add(cur)
                idx.append(cur)
                cur = (cur + step) % k_cur
            unfix = set(D_arr[idx].tolist())

        fixed = D - unfix
        xf = np.zeros(N, dtype=np.int32)
        xf[list(fixed)] = 1
        hit_by_fixed = H @ xf
        rem_rows = np.flatnonzero(hit_by_fixed == 0)
        n_rem = len(rem_rows)
        if n_rem == 0:
            D = fixed
            if len(D) < best_k:
                best_k = len(D)
                save_del(args.out_del, D)
                print(f"  [FREE DROP!] |D|={best_k} => n_keep={N-best_k} (R>={N-best_k+1}) {time.time()-t0:.1f}s", flush=True)
            continue

        free_cols = np.array([v for v in range(N) if v not in fixed], dtype=np.int32)
        A_sub = H[rem_rows][:, free_cols].tocsc()

        # Tiny random jitter encourages moving to brand-new optimal solutions of size r
        c = 1.0 + 1e-4 * rng.random(len(free_cols))
        constraints = LinearConstraint(A_sub, lb=np.ones(n_rem), ub=np.inf)
        integrality = np.ones(len(free_cols), dtype=np.int8)
        bounds = Bounds(0, 1)

        res = milp(
            c=c,
            integrality=integrality,
            bounds=bounds,
            constraints=constraints,
            options={"time_limit": args.subtime, "mip_rel_gap": 0.0, "presolve": True},
        )
        if res.x is not None:
            chosen = free_cols[res.x > 0.5]
            new_D = fixed | set(chosen.tolist())
            # Double check exact validity
            xn = np.zeros(N, dtype=np.int32)
            xn[list(new_D)] = 1
            if int(np.sum((H @ xn) == 0)) == 0:
                if len(new_D) < len(D):
                    D = new_D
                    if len(D) < best_k:
                        best_k = len(D)
                        save_del(args.out_del, D)
                        print(f"  [SOLVED!!] it={it} r={r} rows={n_rem} |D|={best_k} => n_keep={N-best_k} (R>={N-best_k+1}) {time.time()-t0:.1f}s", flush=True)
                elif len(new_D) == len(D):
                    diff = len(new_D ^ D) // 2
                    D = new_D
                    if it % 5 == 0:
                        print(f"it={it} r={r} rows={n_rem} |D|={len(D)} (swapped {diff} verts, status={res.status}) {time.time()-t0:.1f}s", flush=True)
        else:
            if it % 5 == 0:
                print(f"it={it} r={r} rows={n_rem} no_sol (status={res.status}) {time.time()-t0:.1f}s", flush=True)

    print(f"DONE best_k={best_k} => n_keep={N-best_k} (R>={N-best_k+1}) iters={it} {time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
