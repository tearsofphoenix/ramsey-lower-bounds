#!/usr/bin/env python3
"""
z3_cegar.py — Parallel CEGAR SAT solver for two novel multi-block Z_m Ramsey families:
  1) --mode z3   : 3-block Z_m asymmetric graphs (N = 3m) with multiplier orbits
  2) --mode apex : Apex + 2-block Z_m asymmetric graphs (N = 2m + 1) with multiplier orbits
Uses CaDiCaL195 (python-sat) + libc_z3_oracle.dylib (BBMC color-ordered C oracle).
"""
import argparse
import ctypes
import math
import os
import subprocess
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

import networkx as nx
from pysat.solvers import Solver

LIB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "libc_z3_oracle.dylib")
_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        _LIB = ctypes.CDLL(LIB_PATH)
        u8p = ctypes.POINTER(ctypes.c_uint8)
        ip = ctypes.POINTER(ctypes.c_int)
        _LIB.z3_oracle.argtypes = [
            ctypes.c_int, u8p, u8p, u8p, u8p, u8p, u8p,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, ip, ip, ip, ip,
        ]
        _LIB.z3_oracle.restype = ctypes.c_int
        _LIB.z2_apex_oracle.argtypes = [
            ctypes.c_int, u8p, u8p, u8p,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, ip, ip, ip, ip,
        ]
        _LIB.z2_apex_oracle.restype = ctypes.c_int
    return _LIB


def orbits_zm(m, r, include_zero, sym_neg):
    start = 0 if include_zero else 1
    parent = list(range(m))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    for x in range(start, m):
        union(x, (r * x) % m)
        if sym_neg:
            union(x, (-x) % m)

    groups = {}
    for x in range(start, m):
        groups.setdefault(find(x), []).append(x)
    return tuple(sorted(tuple(sorted(v)) for v in groups.values()))


def generate_z3_configs(m, min_vars=24, max_vars=56, max_per_m=14):
    """Generate distinct 3-block Z_m configs with multiplier r (N = 3m)."""
    seen = set()
    out = []
    units = [r for r in range(2, m) if math.gcd(r, m) == 1]
    for r in units:
        cur, ord_r = r, 1
        while cur != 1 and ord_r <= 36:
            cur = (cur * r) % m
            ord_r += 1
        if cur != 1 or ord_r < 3:
            continue
        oA = orbits_zm(m, r, include_zero=False, sym_neg=True)
        for c_sym in (True, False):
            oC = orbits_zm(m, r, include_zero=True, sym_neg=c_sym)
            ctag = "Cs" if c_sym else "Ca"
            # Templates:
            #   full: A0,A1,A2, C01,C02,C12 all independent (6 blocks)
            #   t21 : A0==A1 != A2, C01, C02==C12 (4 blocks)
            #   eqA : A0==A1==A2, C01,C02,C12 independent (4 blocks)
            templates = [
                ("full", 3 * len(oA) + 3 * len(oC)),
                ("t21", 2 * len(oA) + 2 * len(oC)),
                ("eqA", 1 * len(oA) + 3 * len(oC)),
            ]
            for tmpl, V in templates:
                if min_vars <= V <= max_vars:
                    key = (oA, oC, tmpl)
                    if key not in seen:
                        seen.add(key)
                        desc = f"Z3_{m}_{tmpl}_r{r}_o{ord_r}_{ctag}_V{V}"
                        out.append((desc, m, oA, oC, tmpl))

    def score(cfg):
        _, mm, oA, oC, tmpl = cfg
        V = (3 * len(oA) + 3 * len(oC)) if tmpl == "full" else ((2 * len(oA) + 2 * len(oC)) if tmpl == "t21" else (len(oA) + 3 * len(oC)))
        small = sum(len(o) for o in oA if len(o) <= 2) / max(1, mm - 1)
        return (small * 3.0 + abs(V - 42) / 25.0, V)

    out.sort(key=score)
    return out[:max_per_m]


def generate_apex_configs(m, min_vars=24, max_vars=56, max_per_m=14):
    """Generate distinct Apex + 2-block Z_m configs (N = 2m + 1, always A != B)."""
    seen = set()
    out = []
    units = [r for r in range(2, m) if math.gcd(r, m) == 1]
    for r in units:
        cur, ord_r = r, 1
        while cur != 1 and ord_r <= 36:
            cur = (cur * r) % m
            ord_r += 1
        if cur != 1 or ord_r < 3:
            continue
        oA = orbits_zm(m, r, include_zero=False, sym_neg=True)
        for c_sym in (True, False):
            oC = orbits_zm(m, r, include_zero=True, sym_neg=c_sym)
            V = 2 * len(oA) + len(oC)
            if min_vars <= V <= max_vars:
                key = (oA, oC)
                if key not in seen:
                    seen.add(key)
                    ctag = "Cs" if c_sym else "Ca"
                    desc = f"APX_{m}_r{r}_o{ord_r}_{ctag}_V{V}"
                    out.append((desc, m, oA, oC))

    def score(cfg):
        _, mm, oA, oC = cfg
        V = 2 * len(oA) + len(oC)
        small = sum(len(o) for o in oA if len(o) <= 2) / max(1, mm - 1)
        return (small * 3.0 + abs(V - 42) / 25.0, V)

    out.sort(key=score)
    return out[:max_per_m]


def write_z3_g6(m, A0, A1, A2, C01, C02, C12, path):
    n = 3 * m
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for x in range(m):
        for y in range(x + 1, m):
            d = y - x
            if A0[d]:
                G.add_edge(x, y)
            if A1[d]:
                G.add_edge(m + x, m + y)
            if A2[d]:
                G.add_edge(2 * m + x, 2 * m + y)
        for y in range(m):
            d = (y - x) % m
            if C01[d]:
                G.add_edge(x, m + y)
            if C02[d]:
                G.add_edge(x, 2 * m + y)
            if C12[d]:
                G.add_edge(m + x, 2 * m + y)
    nx.write_graph6(G, path, header=False)


def write_apex_g6(m, A, B, C, path):
    n = 2 * m + 1
    apx = 2 * m
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for x in range(m):
        G.add_edge(apx, x)  # apex RED to all of V0, BLUE to all of V1
        for y in range(x + 1, m):
            d = y - x
            if A[d]:
                G.add_edge(x, y)
            if B[d]:
                G.add_edge(m + x, m + y)
        for y in range(m):
            if C[(y - x) % m]:
                G.add_edge(x, m + y)
    nx.write_graph6(G, path, header=False)


def solve_z3_task(task):
    desc, m, oA, oC, tmpl, s, t, time_limit, out_dir = task
    lib = get_lib()

    def alloc_orbs(orbs, vid_ref):
        arr = [0] * m
        for orb in orbs:
            vid_ref[0] += 1
            v = vid_ref[0]
            for x in orb:
                arr[x] = v
        return arr

    vid = [0]
    vA0 = alloc_orbs(oA, vid)
    if tmpl == "full":
        vA1 = alloc_orbs(oA, vid)
        vA2 = alloc_orbs(oA, vid)
        vC01 = alloc_orbs(oC, vid)
        vC02 = alloc_orbs(oC, vid)
        vC12 = alloc_orbs(oC, vid)
    elif tmpl == "t21":
        vA1 = list(vA0)
        vA2 = alloc_orbs(oA, vid)
        vC01 = alloc_orbs(oC, vid)
        vC02 = alloc_orbs(oC, vid)
        vC12 = list(vC02)
    else:  # eqA
        vA1 = list(vA0)
        vA2 = list(vA0)
        vC01 = alloc_orbs(oC, vid)
        vC02 = alloc_orbs(oC, vid)
        vC12 = alloc_orbs(oC, vid)
    V = vid[0]

    var_targets = [[] for _ in range(V + 1)]
    for x in range(1, m):
        var_targets[vA0[x]].append((0, x))
        var_targets[vA1[x]].append((1, x))
        var_targets[vA2[x]].append((2, x))
    for x in range(m):
        var_targets[vC01[x]].append((3, x))
        var_targets[vC02[x]].append((4, x))
        var_targets[vC12[x]].append((5, x))

    arrs = [(ctypes.c_uint8 * m)() for _ in range(6)]
    max_r, max_b = 96, 96
    keep_r, keep_b = 12, 8
    out_r = (ctypes.c_int * (max_r * s))()
    out_b = (ctypes.c_int * (max_b * t))()
    nr_c, nb_c = ctypes.c_int(0), ctypes.c_int(0)

    t0 = time.monotonic()
    solver = Solver(name="cadical195")
    solver.set_phases(list(range(1, V + 1)))

    # Pre-check single orbits
    for vi in range(1, V + 1):
        for a in arrs:
            ctypes.memset(a, 0, m)
        for aid, x in var_targets[vi]:
            arrs[aid][x] = 1
        lib.z3_oracle(m, *arrs, s, t, 1, 0, 1, 1, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
        if nr_c.value > 0:
            solver.add_clause([-vi])

    def edge_var(u, v):
        bu, xu = divmod(u, m)
        bv, xv = divmod(v, m)
        if bu > bv:
            bu, xu, bv, xv = bv, xv, bu, xu
        if bu == bv:
            d = (xv - xu) % m
            return vA0[d] if bu == 0 else (vA1[d] if bu == 1 else vA2[d])
        d = (xv - xu) % m
        if bu == 0 and bv == 1:
            return vC01[d]
        if bu == 0 and bv == 2:
            return vC02[d]
        return vC12[d]

    iters = cr = cb = 0
    status = "TIMEOUT"
    sol_path = None

    while True:
        if time.monotonic() - t0 >= time_limit:
            break
        if not solver.solve():
            status = "UNSAT"
            break
        iters += 1
        pos = {lit for lit in solver.get_model() if lit > 0}
        for a in arrs:
            ctypes.memset(a, 0, m)
        for v in pos:
            if 1 <= v <= V:
                for aid, x in var_targets[v]:
                    arrs[aid][x] = 1

        seed = (iters * 0x9E3779B97F4A7C15 + 47) & 0xFFFFFFFFFFFFFFFF
        lib.z3_oracle(m, *arrs, s, t, max_r, 0, 2, seed, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
        nr = nr_c.value
        nb = 0
        if nr < 8:
            lib.z3_oracle(m, *arrs, s, t, 0, max_b, 2, seed ^ 0x5555555555555555, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
            nb = nb_c.value

        if nr == 0 and nb == 0:
            status = "SOLVED"
            os.makedirs(out_dir, exist_ok=True)
            sol_path = os.path.join(out_dir, f"SOL_Z3_R{s}_{t}_n{3*m}_{desc}.g6")
            write_z3_g6(m, *[[a[i] for i in range(m)] for a in arrs], sol_path)
            break

        if nr > 0:
            cls_r = set()
            for ci in range(nr):
                base = ci * s
                vs = [out_r[base + j] for j in range(s)]
                lits = {-edge_var(vs[i], vs[j]) for i in range(s) for j in range(i + 1, s)}
                cls_r.add(tuple(sorted(lits)))
            for cl in sorted(cls_r, key=len)[:keep_r]:
                solver.add_clause(list(cl))
                cr += 1

        if nb > 0:
            cls_b = set()
            for ci in range(nb):
                base = ci * t
                vs = [out_b[base + j] for j in range(t)]
                lits = {edge_var(vs[i], vs[j]) for i in range(t) for j in range(i + 1, t)}
                cls_b.add(tuple(sorted(lits)))
            for cl in sorted(cls_b, key=len)[:keep_b]:
                solver.add_clause(list(cl))
                cb += 1

    solver.delete()
    return (status, desc, 3 * m, V, iters, cr, cb, time.monotonic() - t0, sol_path)


def solve_apex_task(task):
    desc, m, oA, oC, s, t, time_limit, out_dir = task
    lib = get_lib()

    varA = [0] * m
    varB = [0] * m
    varC = [0] * m
    vid = 0
    for orb in oA:
        vid += 1
        for x in orb:
            varA[x] = vid
    for orb in oA:
        vid += 1
        for x in orb:
            varB[x] = vid
    for orb in oC:
        vid += 1
        for x in orb:
            varC[x] = vid
    V = vid

    var_targets = [[] for _ in range(V + 1)]
    for x in range(1, m):
        var_targets[varA[x]].append((0, x))
        var_targets[varB[x]].append((1, x))
    for x in range(m):
        var_targets[varC[x]].append((2, x))

    A_arr = (ctypes.c_uint8 * m)()
    B_arr = (ctypes.c_uint8 * m)()
    C_arr = (ctypes.c_uint8 * m)()
    max_r, max_b = 96, 96
    keep_r, keep_b = 12, 8
    out_r = (ctypes.c_int * (max_r * s))()
    out_b = (ctypes.c_int * (max_b * t))()
    nr_c, nb_c = ctypes.c_int(0), ctypes.c_int(0)
    apx = 2 * m

    t0 = time.monotonic()
    solver = Solver(name="cadical195")
    solver.set_phases(list(range(1, V + 1)))

    # Pre-check single orbits (super strong for V0 which avoids red K_{s-1}!)
    for vi in range(1, V + 1):
        ctypes.memset(A_arr, 0, m)
        ctypes.memset(B_arr, 0, m)
        ctypes.memset(C_arr, 0, m)
        for aid, x in var_targets[vi]:
            if aid == 0:
                A_arr[x] = 1
            elif aid == 1:
                B_arr[x] = 1
            else:
                C_arr[x] = 1
        lib.z2_apex_oracle(m, A_arr, B_arr, C_arr, s, t, 1, 0, 1, 1, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
        if nr_c.value > 0:
            solver.add_clause([-vi])

    iters = cr = cb = 0
    status = "TIMEOUT"
    sol_path = None

    while True:
        if time.monotonic() - t0 >= time_limit:
            break
        if not solver.solve():
            status = "UNSAT"
            break
        iters += 1
        pos = {lit for lit in solver.get_model() if lit > 0}
        ctypes.memset(A_arr, 0, m)
        ctypes.memset(B_arr, 0, m)
        ctypes.memset(C_arr, 0, m)
        for v in pos:
            if 1 <= v <= V:
                for aid, x in var_targets[v]:
                    if aid == 0:
                        A_arr[x] = 1
                    elif aid == 1:
                        B_arr[x] = 1
                    else:
                        C_arr[x] = 1

        seed = (iters * 0x9E3779B97F4A7C15 + 53) & 0xFFFFFFFFFFFFFFFF
        lib.z2_apex_oracle(m, A_arr, B_arr, C_arr, s, t, max_r, 0, 2, seed, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
        nr = nr_c.value
        nb = 0
        if nr < 8:
            lib.z2_apex_oracle(m, A_arr, B_arr, C_arr, s, t, 0, max_b, 2, seed ^ 0x5555555555555555, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
            nb = nb_c.value

        if nr == 0 and nb == 0:
            status = "SOLVED"
            os.makedirs(out_dir, exist_ok=True)
            sol_path = os.path.join(out_dir, f"SOL_APX_R{s}_{t}_n{2*m+1}_{desc}.g6")
            write_apex_g6(m, [A_arr[i] for i in range(m)], [B_arr[i] for i in range(m)], [C_arr[i] for i in range(m)], sol_path)
            break

        if nr > 0:
            cls_r = set()
            for ci in range(nr):
                base = ci * s
                vs = [out_r[base + j] for j in range(s) if out_r[base + j] != apx]
                lits = set()
                for i in range(len(vs)):
                    u = vs[i]
                    for j in range(i + 1, len(vs)):
                        v = vs[j]
                        if u < m and v < m:
                            lits.add(-varA[(v - u) % m])
                        elif u >= m and v >= m:
                            lits.add(-varB[(v - u) % m])
                        elif u < m:
                            lits.add(-varC[(v - m - u) % m])
                        else:
                            lits.add(-varC[(u - m - v) % m])
                cls_r.add(tuple(sorted(lits)))
            for cl in sorted(cls_r, key=len)[:keep_r]:
                solver.add_clause(list(cl))
                cr += 1

        if nb > 0:
            cls_b = set()
            for ci in range(nb):
                base = ci * t
                vs = [out_b[base + j] for j in range(t) if out_b[base + j] != apx]
                lits = set()
                for i in range(len(vs)):
                    u = vs[i]
                    for j in range(i + 1, len(vs)):
                        v = vs[j]
                        if u < m and v < m:
                            lits.add(varA[(v - u) % m])
                        elif u >= m and v >= m:
                            lits.add(varB[(v - u) % m])
                        elif u < m:
                            lits.add(varC[(v - m - u) % m])
                        else:
                            lits.add(varC[(u - m - v) % m])
                cls_b.add(tuple(sorted(lits)))
            for cl in sorted(cls_b, key=len)[:keep_b]:
                solver.add_clause(list(cl))
                cb += 1

    solver.delete()
    return (status, desc, 2 * m + 1, V, iters, cr, cb, time.monotonic() - t0, sol_path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["z3", "apex"], required=True)
    ap.add_argument("--s", type=int, required=True)
    ap.add_argument("--t", type=int, required=True)
    ap.add_argument("--m-min", type=int, required=True)
    ap.add_argument("--m-max", type=int, required=True)
    ap.add_argument("--min-vars", type=int, default=26)
    ap.add_argument("--max-vars", type=int, default=56)
    ap.add_argument("--time-per-cfg", type=float, default=25.0)
    ap.add_argument("--max-per-m", type=int, default=14)
    ap.add_argument("--max-tasks", type=int, default=200)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--out-dir", type=str, default="runs/z3_cegar")
    args = ap.parse_args()

    tasks = []
    if args.mode == "z3":
        for m in range(args.m_min, args.m_max + 1):
            for desc, mm, oA, oC, tmpl in generate_z3_configs(m, args.min_vars, args.max_vars, args.max_per_m):
                tasks.append((desc, mm, oA, oC, tmpl, args.s, args.t, args.time_per_cfg, args.out_dir))
        worker_fn = solve_z3_task
        n_desc = f"N={3*args.m_min}..{3*args.m_max}"
    else:
        for m in range(args.m_min, args.m_max + 1):
            for desc, mm, oA, oC in generate_apex_configs(m, args.min_vars, args.max_vars, args.max_per_m):
                tasks.append((desc, mm, oA, oC, args.s, args.t, args.time_per_cfg, args.out_dir))
        worker_fn = solve_apex_task
        n_desc = f"N={2*args.m_min+1}..{2*args.m_max+1}"

    if args.max_tasks > 0 and len(tasks) > args.max_tasks:
        tasks = tasks[:args.max_tasks]
    print(f"{args.mode.upper()}-CEGAR R({args.s},{args.t}) M={args.m_min}..{args.m_max} ({n_desc}): {len(tasks)} tasks", flush=True)

    solved, unsat, timeout = [], 0, 0
    t0 = time.monotonic()
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(worker_fn, tk) for tk in tasks]
        for fut in as_completed(futs):
            status, desc, n, V, iters, cr, cb, dt, sp = fut.result()
            if status == "SOLVED":
                solved.append((n, desc, sp))
                print(f"\n*** !!! SOLVED {args.mode.upper()} R({args.s},{args.t}) >= {n+1} (n={n}) [{desc}] V={V} it={iters} cl=({cr},{cb}) {dt:.2f}s -> {sp} ***\n", flush=True)
                p1 = subprocess.run(["./ram3", "check", str(args.s), str(args.t), sp], capture_output=True, text=True)
                p2 = subprocess.run(["./verify_bk", str(args.s), str(args.t), sp], capture_output=True, text=True)
                print(f"    ram3 check: {p1.stdout.strip()}", flush=True)
                print(f"    verify_bk : {p2.stdout.strip()}", flush=True)
            elif status == "UNSAT":
                unsat += 1
                if unsat <= 15 or unsat % 20 == 0:
                    print(f"[UNSAT #{unsat:3d}] n={n:3d} {desc:34s} V={V:2d} it={iters:4d} cl=({cr},{cb}) {dt:.2f}s", flush=True)
            else:
                timeout += 1
                print(f"[TIME  #{timeout:3d}] n={n:3d} {desc:34s} V={V:2d} it={iters:4d} cl=({cr},{cb}) {dt:.1f}s", flush=True)
    print(f"{args.mode.upper()} SWEEP DONE in {time.monotonic()-t0:.1f}s: solved={len(solved)} unsat={unsat} timeout={timeout}", flush=True)


if __name__ == "__main__":
    main()
