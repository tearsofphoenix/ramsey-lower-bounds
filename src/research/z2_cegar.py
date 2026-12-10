#!/usr/bin/env python3
"""
z2_cegar.py — Parallel CEGAR SAT solver for 2-block Z_m-invariant ASYMMETRIC graphs (A != B, C)
with multiplier orbits x -> r*x (mod m).
Combines AlexxRussell's 2-block Z_m asymmetric class with jamesal1's multiplier-orbit CEGAR SAT!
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

LIB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "libc_z2_oracle.dylib")
_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        _LIB = ctypes.CDLL(LIB_PATH)
        _LIB.z2_oracle.argtypes = [
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
        ]
        _LIB.z2_oracle.restype = ctypes.c_int
    return _LIB


def orbits_zm(m, r, include_zero, sym_neg):
    """Partition Z_m (or Z_m\\{0}) into orbits under x -> r*x (and x -> -x if sym_neg)."""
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


def generate_z2_configs(m, min_vars=18, max_vars=56, max_per_m=12):
    """Generate distinct (desc, m, orbsA, orbsB, orbsC) for 2-block Z_m with multiplier r."""
    seen = set()
    out = []
    units = [r for r in range(2, m) if math.gcd(r, m) == 1]
    for r in units:
        cur, ord_r = r, 1
        while cur != 1 and ord_r <= 24:
            cur = (cur * r) % m
            ord_r += 1
        if cur != 1 or ord_r < 3:
            continue
        orbs_ab = orbits_zm(m, r, include_zero=False, sym_neg=True)
        for c_sym in (True, False):
            orbs_c = orbits_zm(m, r, include_zero=True, sym_neg=c_sym)
            # Mode 1: A != B independent!
            V = 2 * len(orbs_ab) + len(orbs_c)
            if min_vars <= V <= max_vars:
                key = (orbs_ab, orbs_c, "asymAB")
                if key not in seen:
                    seen.add(key)
                    tag = "Csym" if c_sym else "Casym"
                    desc = f"Z2x{m}_r{r}_o{ord_r}_{tag}_V{V}"
                    out.append((desc, m, orbs_ab, orbs_ab, orbs_c, False))
            # Mode 2: A == B (symmetric blocks, still allows arbitrary C!)
            V2 = len(orbs_ab) + len(orbs_c)
            if min_vars <= V2 <= max_vars:
                key2 = (orbs_ab, orbs_c, "eqAB")
                if key2 not in seen:
                    seen.add(key2)
                    tag = "Csym" if c_sym else "Casym"
                    desc = f"Z2eq{m}_r{r}_o{ord_r}_{tag}_V{V2}"
                    out.append((desc, m, orbs_ab, None, orbs_c, True))
    # Sort by uniformity & V ascending (fast wins first!)
    def score(cfg):
        _, mm, oA, oB, oC, eqAB = cfg
        V = len(oA) + (0 if eqAB else len(oB)) + len(oC)
        small = sum(len(o) for o in oA if len(o) <= 2) / max(1, mm - 1)
        return (small * 2.0 + V / 40.0, V)

    out.sort(key=score)
    return out[:max_per_m]


def write_z2_g6(m, A, B, C, path):
    n = 2 * m
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for x in range(m):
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


def solve_z2_config(task):
    desc, m, orbsA, orbsB, orbsC, eqAB, s, t, time_limit, out_dir = task
    lib = get_lib()

    varA = [0] * m
    varB = [0] * m
    varC = [0] * m
    vid = 0
    for orb in orbsA:
        vid += 1
        for x in orb:
            varA[x] = vid
    if eqAB:
        varB = list(varA)
    else:
        for orb in orbsB:
            vid += 1
            for x in orb:
                varB[x] = vid
    for orb in orbsC:
        vid += 1
        for x in orb:
            varC[x] = vid
    V = vid

    # Map var -> list of (which_arr, x)
    var_targets = [[] for _ in range(V + 1)]
    for x in range(1, m):
        var_targets[varA[x]].append((0, x))
        if not eqAB:
            var_targets[varB[x]].append((1, x))
        else:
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
    nr_c = ctypes.c_int(0)
    nb_c = ctypes.c_int(0)

    t0 = time.monotonic()
    solver = Solver(name="cadical195")
    solver.set_phases(list(range(1, V + 1)))

    # Pre-check single orbits: if a single orbit alone already produces red K_s, forbid it!
    for vi in range(1, V + 1):
        ctypes.memset(A_arr, 0, m)
        ctypes.memset(B_arr, 0, m)
        ctypes.memset(C_arr, 0, m)
        for arr_id, x in var_targets[vi]:
            if arr_id == 0:
                A_arr[x] = 1
            elif arr_id == 1:
                B_arr[x] = 1
            else:
                C_arr[x] = 1
        lib.z2_oracle(m, A_arr, B_arr, C_arr, s, t, 1, 0, 1, 1, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
        if nr_c.value > 0:
            solver.add_clause([-vi])

    iters = 0
    clauses_r = 0
    clauses_b = 0
    status = "TIMEOUT"
    sol_path = None

    while True:
        if time.monotonic() - t0 >= time_limit:
            status = "TIMEOUT"
            break
        if not solver.solve():
            status = "UNSAT"
            break
        iters += 1
        model = solver.get_model()
        pos = {lit for lit in model if lit > 0}
        ctypes.memset(A_arr, 0, m)
        ctypes.memset(B_arr, 0, m)
        ctypes.memset(C_arr, 0, m)
        for v in pos:
            if 1 <= v <= V:
                for arr_id, x in var_targets[v]:
                    if arr_id == 0:
                        A_arr[x] = 1
                    elif arr_id == 1:
                        B_arr[x] = 1
                    else:
                        C_arr[x] = 1

        seed = (iters * 0x9E3779B97F4A7C15 + 31) & 0xFFFFFFFFFFFFFFFF
        lib.z2_oracle(m, A_arr, B_arr, C_arr, s, t, max_r, 0, 2, seed, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
        nr = nr_c.value
        nb = 0
        if nr < 8:
            lib.z2_oracle(m, A_arr, B_arr, C_arr, s, t, 0, max_b, 2, seed ^ 0x5555555555555555, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
            nb = nb_c.value

        if nr == 0 and nb == 0:
            status = "SOLVED"
            os.makedirs(out_dir, exist_ok=True)
            sol_path = os.path.join(out_dir, f"SOL_Z2_R{s}_{t}_n{2*m}_{desc}.g6")
            write_z2_g6(m, [A_arr[i] for i in range(m)], [B_arr[i] for i in range(m)], [C_arr[i] for i in range(m)], sol_path)
            break

        if nr > 0:
            cls_r = set()
            for ci in range(nr):
                base = ci * s
                vs = [out_r[base + j] for j in range(s)]
                lits = set()
                for i in range(s):
                    u = vs[i]
                    for j in range(i + 1, s):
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
            cls_r_s = sorted(cls_r, key=len)
            for cl in cls_r_s[:keep_r]:
                solver.add_clause(list(cl))
                clauses_r += 1

        if nb > 0:
            cls_b = set()
            for ci in range(nb):
                base = ci * t
                vs = [out_b[base + j] for j in range(t)]
                lits = set()
                for i in range(t):
                    u = vs[i]
                    for j in range(i + 1, t):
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
            cls_b_s = sorted(cls_b, key=len)
            for cl in cls_b_s[:keep_b]:
                solver.add_clause(list(cl))
                clauses_b += 1

    solver.delete()
    return (status, desc, 2 * m, V, iters, clauses_r, clauses_b, time.monotonic() - t0, sol_path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--s", type=int, required=True)
    ap.add_argument("--t", type=int, required=True)
    ap.add_argument("--m-min", type=int, required=True)
    ap.add_argument("--m-max", type=int, required=True)
    ap.add_argument("--min-vars", type=int, default=20)
    ap.add_argument("--max-vars", type=int, default=56)
    ap.add_argument("--time-per-cfg", type=float, default=20.0)
    ap.add_argument("--max-per-m", type=int, default=12)
    ap.add_argument("--max-tasks", type=int, default=200)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--out-dir", type=str, default="runs/z2_cegar")
    args = ap.parse_args()

    tasks = []
    for m in range(args.m_min, args.m_max + 1):
        for desc, mm, oA, oB, oC, eqAB in generate_z2_configs(m, args.min_vars, args.max_vars, args.max_per_m):
            tasks.append((desc, mm, oA, oB, oC, eqAB, args.s, args.t, args.time_per_cfg, args.out_dir))
    tasks.sort(key=lambda x: (len(x[2]) + (0 if x[5] else len(x[3])) + len(x[4]), x[1]))
    if args.max_tasks > 0 and len(tasks) > args.max_tasks:
        tasks = tasks[:args.max_tasks]
    print(f"Z2-CEGAR R({args.s},{args.t}) M={args.m_min}..{args.m_max} (N={2*args.m_min}..{2*args.m_max}): {len(tasks)} tasks", flush=True)

    solved, unsat, timeout = [], 0, 0
    t0 = time.monotonic()
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(solve_z2_config, tk) for tk in tasks]
        for fut in as_completed(futs):
            status, desc, n, V, iters, cr, cb, dt, sp = fut.result()
            if status == "SOLVED":
                solved.append((n, desc, sp))
                print(f"\n*** !!! SOLVED Z2 R({args.s},{args.t}) >= {n+1} (n={n}) [{desc}] V={V} it={iters} cl=({cr},{cb}) {dt:.2f}s -> {sp} ***\n", flush=True)
                p1 = subprocess.run(["./ram3", "check", str(args.s), str(args.t), sp], capture_output=True, text=True)
                p2 = subprocess.run(["./verify_bk", str(args.s), str(args.t), sp], capture_output=True, text=True)
                print(f"    ram3 check: {p1.stdout.strip()}", flush=True)
                print(f"    verify_bk : {p2.stdout.strip()}", flush=True)
            elif status == "UNSAT":
                unsat += 1
                if unsat <= 15 or unsat % 20 == 0:
                    print(f"[UNSAT #{unsat:3d}] n={n:3d} {desc:30s} V={V:2d} it={iters:4d} cl=({cr},{cb}) {dt:.2f}s", flush=True)
            else:
                timeout += 1
                print(f"[TIME  #{timeout:3d}] n={n:3d} {desc:30s} V={V:2d} it={iters:4d} cl=({cr},{cb}) {dt:.1f}s", flush=True)
    print(f"Z2 SWEEP DONE in {time.monotonic()-t0:.1f}s: solved={len(solved)} unsat={unsat} timeout={timeout}", flush=True)


if __name__ == "__main__":
    main()
