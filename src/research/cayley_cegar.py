#!/usr/bin/env python3
"""
cayley_cegar.py — Parallel CEGAR SAT solver for Cayley graphs with multiplier/automorphism orbits
over abelian groups and dihedral groups D_m.
Uses CaDiCaL195 (python-sat) + libc_oracle.dylib (BBMC color-ordered C clique oracle).
"""
import argparse
import ctypes
import itertools
import math
import os
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

import networkx as nx
from pysat.solvers import Solver

LIB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "libc_oracle.dylib")
_LIB = None


def get_lib():
    global _LIB
    if _LIB is None:
        _LIB = ctypes.CDLL(LIB_PATH)
        _LIB.cayley_oracle.argtypes = [
            ctypes.c_int, ctypes.c_int,
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
        ]
        _LIB.cayley_oracle.restype = ctypes.c_int
    return _LIB


def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def partitions(k, max_val=None):
    if max_val is None:
        max_val = k
    if k == 0:
        yield ()
        return
    for first in range(min(k, max_val), 0, -1):
        for rest in partitions(k - first, first):
            yield (first,) + rest


def abelian_groups_of_order(n):
    """Return all finite abelian groups of order n as tuples of cyclic factors (invariant factors / prime powers)."""
    fac = factorize(n)
    prime_parts = []
    for p, e in sorted(fac.items()):
        opts = []
        for part in partitions(e):
            opts.append(tuple(p ** a for a in part))
        prime_parts.append(opts)
    groups = []
    for combo in itertools.product(*prime_parts):
        # Combine coprime cyclic factors into invariant-factor-like canonical form, or keep prime-power tuple
        # Prime-power decomposition is cleaner for diagonal automorphisms!
        dims = tuple(sorted([d for sub in combo for d in sub], reverse=True))
        groups.append(dims)
    return groups


def build_abelian_table(dims):
    """Return (n, diff_mat_flat, inv_map, elems) for direct product of Z_{d_i}."""
    n = 1
    for d in dims:
        n *= d
    elems = list(itertools.product(*[range(d) for d in dims]))
    idx = {e: i for i, e in enumerate(elems)}
    k = len(dims)
    diff = [0] * (n * n)
    inv = [0] * n
    for i, a in enumerate(elems):
        inv[i] = idx[tuple((-a[c]) % dims[c] for c in range(k))]
        row_off = i * n
        for j, b in enumerate(elems):
            diff[row_off + j] = idx[tuple((b[c] - a[c]) % dims[c] for c in range(k))]
    return n, diff, inv, elems, idx


def build_dihedral_table(m):
    """Dihedral group D_m of order 2m: (x, 0)=r^x, (x, 1)=s*r^x, with s*r^x*s = r^{-x}."""
    n = 2 * m
    # Index: x (0..m-1) for (x,0); m+x for (x,1)
    # Inverse: (x,0)^-1 = (-x,0); (x,1)^-1 = (x,1)
    # Product:
    #   (x,0)*(y,0) = (x+y, 0)
    #   (x,0)*(y,1) = (y-x, 1)  [since r^x * s * r^y = s * r^{y-x}]
    #   (x,1)*(y,0) = (x+y, 1)  [since s * r^x * r^y = s * r^{x+y}]
    #   (x,1)*(y,1) = (y-x, 0)  [since s * r^x * s * r^y = r^{y-x}]
    inv = [0] * n
    for x in range(m):
        inv[x] = (-x) % m
        inv[m + x] = m + x
    diff = [0] * (n * n)
    for u in range(n):
        iu = inv[u]
        ib, ix = (0, iu) if iu < m else (1, iu - m)
        row_off = u * n
        for v in range(n):
            vb, vx = (0, v) if v < m else (1, v - m)
            if ib == 0 and vb == 0:
                res = (ix + vx) % m
            elif ib == 0 and vb == 1:
                res = m + ((vx - ix) % m)
            elif ib == 1 and vb == 0:
                res = m + ((ix + vx) % m)
            else:
                res = (vx - ix) % m
            diff[row_off + v] = res
    return n, diff, inv


def build_semidirect_table(m, q, a):
    """Non-abelian semidirect product Z_m |x_a Z_q of order m*q, where a^q == 1 (mod m), a != 1."""
    n = m * q
    apow = [1] * q
    for y in range(1, q):
        apow[y] = (apow[y - 1] * a) % m
    inv = [0] * n
    for y in range(q):
        iy = (-y) % q
        aiy = apow[iy]
        for x in range(m):
            ix = (-aiy * x) % m
            inv[y * m + x] = iy * m + ix
    diff = [0] * (n * n)
    for u in range(n):
        iu = inv[u]
        iy, ix = divmod(iu, m)
        aiy = apow[iy]
        row_off = u * n
        for v in range(n):
            vy, vx = divmod(v, m)
            rx = (ix + aiy * vx) % m
            ry = (iy + vy) % q
            diff[row_off + v] = ry * m + rx
    return n, diff, inv, apow


def orbits_from_generators(n, inv, aut_maps):
    """Partition {1..n-1} into orbits closed under inv and all automorphisms in aut_maps."""
    parent = list(range(n))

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

    for x in range(1, n):
        union(x, inv[x])
        for am in aut_maps:
            union(x, am[x])

    groups = {}
    for x in range(1, n):
        r = find(x)
        groups.setdefault(r, []).append(x)
    orbs = sorted(tuple(sorted(v)) for v in groups.values())
    return tuple(orbs)


def canonical_tup(dims, tup):
    """Canonicalize multiplier tuple modulo permuting identical cyclic factors in dims."""
    res = list(tup)
    i = 0
    while i < len(dims):
        j = i + 1
        while j < len(dims) and dims[j] == dims[i]:
            j += 1
        if j - i > 1:
            res[i:j] = sorted(res[i:j])
        i = j
    return tuple(res)


def orbit_quality(n, orbs):
    """Lower is better: penalize fixed points / tiny orbits (size <= 2), prefer V in 30..52."""
    small = sum(len(o) for o in orbs if len(o) <= 2)
    small_frac = small / max(1, n - 1)
    V = len(orbs)
    v_pen = abs(V - 44) / 25.0
    return small_frac * 3.0 + v_pen


def generate_orbit_configs(n, min_vars=18, max_vars=62, max_per_group=18, include_dihedral=True, include_semidirect=True, semidirect_only=False):
    """Generate distinct, deduplicated, high-uniformity (group_desc, n, diff, orbits) tasks for order n."""
    configs = []

    if not semidirect_only:
        # 1. Abelian groups
        for dims in abelian_groups_of_order(n):
            n_chk, diff, inv, elems, idx = build_abelian_table(dims)
            assert n_chk == n
            k = len(dims)
            unit_lists = [[u for u in range(1, d) if math.gcd(u, d) == 1] for d in dims]
            seen_orbs = set()
            found_this = []

            cand_tuples = []
            # Scalar multipliers mod lcm(dims)
            L = 1
            for d in dims:
                L = math.lcm(L, d)
            for u in range(1, L):
                if math.gcd(u, L) == 1:
                    cand_tuples.append(canonical_tup(dims, tuple(u % d for d in dims)))

            # Small-order diagonal multipliers
            small_ul = []
            for d, ul in zip(dims, unit_lists):
                su = []
                for u in ul:
                    cur, ord_u = u, 1
                    while cur != 1 and ord_u <= 16:
                        cur = (cur * u) % d
                        ord_u += 1
                    if cur == 1:
                        su.append(u)
                small_ul.append(su[:24])
            tot_diag = 1
            for su in small_ul:
                tot_diag *= len(su)
            if tot_diag <= 6000:
                for tup in itertools.product(*small_ul):
                    cand_tuples.append(canonical_tup(dims, tup))
            else:
                for su_cap in [8]:
                    for tup in itertools.product(*[su[:su_cap] for su in small_ul]):
                        cand_tuples.append(canonical_tup(dims, tup))

            good_ams = []
            for tup in dict.fromkeys(cand_tuples):
                cur = list(tup)
                ord_t = 1
                while any(c != 1 for c in cur) and ord_t <= 24:
                    cur = [(cur[i] * tup[i]) % dims[i] for i in range(k)]
                    ord_t += 1
                if any(c != 1 for c in cur):
                    continue
                am = [idx[tuple((elems[x][c] * tup[c]) % dims[c] for c in range(k))] for x in range(n)]
                orbs = orbits_from_generators(n, inv, [am])
                V = len(orbs)
                if min_vars <= V <= max_vars and orbs not in seen_orbs:
                    seen_orbs.add(orbs)
                    gname = "x".join(f"Z{d}" for d in dims) + f"_m{tup}_o{ord_t}_V{V}"
                    found_this.append((gname, n, diff, orbs))
                if V > max_vars and ord_t <= 6 and len(good_ams) < 12:
                    good_ams.append((tup, ord_t, am))

            # Also combine pairs of small-order multipliers if few configs found
            if len(found_this) < 6 and len(good_ams) >= 2:
                for i in range(len(good_ams)):
                    for j in range(i + 1, len(good_ams)):
                        t1, o1, am1 = good_ams[i]
                        t2, o2, am2 = good_ams[j]
                        orbs = orbits_from_generators(n, inv, [am1, am2])
                        V = len(orbs)
                        if min_vars <= V <= max_vars and orbs not in seen_orbs:
                            seen_orbs.add(orbs)
                            gname = "x".join(f"Z{d}" for d in dims) + f"_m{t1}+{t2}_V{V}"
                            found_this.append((gname, n, diff, orbs))

            found_this.sort(key=lambda x: orbit_quality(n, x[3]))
            configs.extend(found_this[:max_per_group])

        # 2. Dihedral group D_m if n is even (deduplicated: b in {0, 1} only!)
        if include_dihedral and n % 2 == 0:
            m = n // 2
            n_chk, diff, inv = build_dihedral_table(m)
            seen_orbs = set()
            found_d = []
            units = [a for a in range(1, m) if math.gcd(a, m) == 1]
            for a in units:
                cur, ord_a = a, 1
                while cur != 1 and ord_a <= 20:
                    cur = (cur * a) % m
                    ord_a += 1
                if cur != 1:
                    continue
                for b in (0, 1):
                    am = [(a * x) % m for x in range(m)] + [m + ((a * x + b) % m) for x in range(m)]
                    orbs = orbits_from_generators(n, inv, [am])
                    V = len(orbs)
                    if min_vars <= V <= max_vars and orbs not in seen_orbs:
                        seen_orbs.add(orbs)
                        gname = f"D{m}_a{a}_b{b}_o{ord_a}_V{V}"
                        found_d.append((gname, n, diff, orbs))
            found_d.sort(key=lambda x: orbit_quality(n, x[3]))
            configs.extend(found_d[:max(4, max_per_group // 2)])

    # 3. Non-abelian semidirect products Z_m |x_a Z_q (q >= 3)
    if include_semidirect:
        for q in range(3, 17):
            if n % q != 0:
                continue
            m = n // q
            if m < 7:
                continue
            # Find distinct non-trivial actions a in Z_m^* with a^q == 1 (mod m), modulo subgroup <a^k>
            seen_act = set()
            acts = []
            for a in range(2, m):
                if math.gcd(a, m) == 1 and pow(a, q, m) == 1:
                    # Canonicalize by the cyclic subgroup generated by a
                    sub = set()
                    cur = a
                    while cur not in sub:
                        sub.add(cur)
                        cur = (cur * a) % m
                    key = tuple(sorted(sub))
                    if key not in seen_act:
                        seen_act.add(key)
                        acts.append(a)
            for a in acts[:4]:
                n_chk, diff, inv, apow = build_semidirect_table(m, q, a)
                seen_orbs = set()
                found_sd = []
                units = [r for r in range(1, m) if math.gcd(r, m) == 1]
                for r in units:
                    cur, ord_r = r, 1
                    while cur != 1 and ord_r <= 20:
                        cur = (cur * r) % m
                        ord_r += 1
                    if cur != 1:
                        continue
                    for b in (0, 1):
                        am = [0] * n
                        for y in range(q):
                            shift = (b * (1 - apow[y])) % m
                            base = y * m
                            for x in range(m):
                                am[base + x] = base + ((r * x + shift) % m)
                        orbs = orbits_from_generators(n, inv, [am])
                        V = len(orbs)
                        if min_vars <= V <= max_vars and orbs not in seen_orbs:
                            seen_orbs.add(orbs)
                            gname = f"SD_Z{m}xZ{q}_a{a}_r{r}_b{b}_V{V}"
                            found_sd.append((gname, n, diff, orbs))
                found_sd.sort(key=lambda x: orbit_quality(n, x[3]))
                configs.extend(found_sd[:max(4, max_per_group // 2)])

    return configs


def write_g6_from_red(n, diff, red_set, path):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for u in range(n):
        row = u * n
        for v in range(u + 1, n):
            if red_set[diff[row + v]]:
                G.add_edge(u, v)
    nx.write_graph6(G, path, header=False)


def solve_one_config(task):
    gname, n, diff, orbs, s, t, time_limit, out_dir = task
    lib = get_lib()
    V = len(orbs)
    nw = (n + 63) // 64
    elem_to_var = [0] * n  # 1..V
    for vi, orb in enumerate(orbs, 1):
        for x in orb:
            elem_to_var[x] = vi

    diff_arr = (ctypes.c_int * (n * n))(*diff)
    red_arr = (ctypes.c_uint8 * n)()
    max_r, max_b = 96, 96
    keep_r, keep_b = 12, 8
    out_r = (ctypes.c_int * (max_r * s))()
    out_b = (ctypes.c_int * (max_b * t))()
    nr_c = ctypes.c_int(0)
    nb_c = ctypes.c_int(0)

    t0 = time.monotonic()
    solver = Solver(name="cadical195")
    solver.set_phases(list(range(1, V + 1)))

    # Pre-check single orbits: if a single orbit alone already has red K_s, forbid it!
    unit_forced = 0
    for vi, orb in enumerate(orbs, 1):
        ctypes.memset(red_arr, 0, n)
        for x in orb:
            red_arr[x] = 1
        lib.cayley_oracle(n, nw, diff_arr, red_arr, s, t, 1, 0, 1, 1, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
        if nr_c.value > 0:
            solver.add_clause([-vi])
            unit_forced += 1
        # Check complement (all red except this orbit)
        ctypes.memset(red_arr, 1, n)
        red_arr[0] = 0
        for x in orb:
            red_arr[x] = 0
        lib.cayley_oracle(n, nw, diff_arr, red_arr, s, t, 0, 1, 1, 2, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
        if nb_c.value > 0:
            solver.add_clause([vi])
            unit_forced += 1

    iters = 0
    clauses_r = 0
    clauses_b = 0
    status = "TIMEOUT"
    sol_path = None

    while True:
        elapsed = time.monotonic() - t0
        if elapsed >= time_limit:
            status = "TIMEOUT"
            break
        sat = solver.solve()
        if not sat:
            status = "UNSAT"
            break
        iters += 1
        model = solver.get_model()
        pos_vars = {lit for lit in model if lit > 0}
        # Build red_arr from model
        ctypes.memset(red_arr, 0, n)
        for vi in pos_vars:
            if 1 <= vi <= V:
                for x in orbs[vi - 1]:
                    red_arr[x] = 1

        # First check red K_s (super fast!) and blue K_t
        seed = (iters * 0x9E3779B97F4A7C15 + 17) & 0xFFFFFFFFFFFFFFFF
        lib.cayley_oracle(n, nw, diff_arr, red_arr, s, t, max_r, 0, 2, seed, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
        nr = nr_c.value
        nb = 0
        if nr < 8:
            lib.cayley_oracle(n, nw, diff_arr, red_arr, s, t, 0, max_b, 2, seed ^ 0x5555555555555555, out_r, out_b, ctypes.byref(nr_c), ctypes.byref(nb_c))
            nb = nb_c.value

        if nr == 0 and nb == 0:
            status = "SOLVED"
            os.makedirs(out_dir, exist_ok=True)
            sol_path = os.path.join(out_dir, f"SOL_R{s}_{t}_n{n}_{gname}.g6")
            red_list = [red_arr[i] for i in range(n)]
            write_g6_from_red(n, diff, red_list, sol_path)
            break

        # Add shortest distinct orbit-set blocking clauses
        if nr > 0:
            cls_r = set()
            for ci in range(nr):
                base = ci * s
                vs = [out_r[base + j] for j in range(s)]
                lits = set()
                for a_i in range(s):
                    u = vs[a_i]
                    row = u * n
                    for b_i in range(a_i + 1, s):
                        v = vs[b_i]
                        lits.add(-elem_to_var[diff[row + v]])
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
                for a_i in range(t):
                    u = vs[a_i]
                    row = u * n
                    for b_i in range(a_i + 1, t):
                        v = vs[b_i]
                        lits.add(elem_to_var[diff[row + v]])
                cls_b.add(tuple(sorted(lits)))
            cls_b_s = sorted(cls_b, key=len)
            for cl in cls_b_s[:keep_b]:
                solver.add_clause(list(cl))
                clauses_b += 1

    solver.delete()
    elapsed = time.monotonic() - t0
    return (status, gname, n, V, iters, clauses_r, clauses_b, unit_forced, elapsed, sol_path)


def test_r5_12():
    """Verify against jamesal1's R(5,12) >= 225: Z16 x Z2 x Z7, multiplier x -> 31x (mod 16, 2, 7), 49 vars."""
    dims = (16, 2, 7)
    n, diff, inv, elems, idx = build_abelian_table(dims)
    tup = (31 % 16, 31 % 2, 31 % 7)  # (15, 1, 3)
    am = [idx[tuple((elems[x][c] * tup[c]) % dims[c] for c in range(3))] for x in range(n)]
    orbs = orbits_from_generators(n, inv, [am])
    print(f"Calibration R(5,12) Z16xZ2xZ7 mult 31: n={n}, V={len(orbs)} orbit vars", flush=True)
    res = solve_one_config(("Z16xZ2xZ7_m31", n, diff, orbs, 5, 12, 60.0, "runs/cegar_cal"))
    print("RESULT:", res, flush=True)
    if res[0] == "SOLVED" and res[9]:
        p1 = subprocess.run(["./ram3", "check", "5", "12", res[9]], capture_output=True, text=True)
        p2 = subprocess.run(["./verify_bk", "5", "12", res[9]], capture_output=True, text=True)
        print("ram3 check:", p1.stdout.strip())
        print("verify_bk :", p2.stdout.strip())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--calibrate", action="store_true")
    ap.add_argument("--s", type=int, default=6)
    ap.add_argument("--t", type=int, default=10)
    ap.add_argument("--n-min", type=int, default=204)
    ap.add_argument("--n-max", type=int, default=225)
    ap.add_argument("--min-vars", type=int, default=20)
    ap.add_argument("--max-vars", type=int, default=56)
    ap.add_argument("--time-per-cfg", type=float, default=25.0)
    ap.add_argument("--max-per-group", type=int, default=15)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--out-dir", type=str, default="runs/cegar")
    ap.add_argument("--no-dihedral", action="store_true")
    ap.add_argument("--no-semidirect", action="store_true")
    ap.add_argument("--semidirect-only", action="store_true")
    ap.add_argument("--sort", choices=["v_asc", "quality"], default="v_asc")
    ap.add_argument("--max-tasks", type=int, default=300)
    args = ap.parse_args()

    if args.calibrate:
        test_r5_12()
        return

    tasks = []
    for n in range(args.n_min, args.n_max + 1):
        cfgs = generate_orbit_configs(
            n,
            min_vars=args.min_vars,
            max_vars=args.max_vars,
            max_per_group=args.max_per_group,
            include_dihedral=not args.no_dihedral,
            include_semidirect=not args.no_semidirect,
            semidirect_only=args.semidirect_only,
        )
        for gname, nn, diff, orbs in cfgs:
            tasks.append((gname, nn, diff, orbs, args.s, args.t, args.time_per_cfg, args.out_dir))

    if args.sort == "v_asc":
        tasks.sort(key=lambda x: (len(x[3]), orbit_quality(x[1], x[3]), x[1]))
    else:
        tasks.sort(key=lambda x: (orbit_quality(x[1], x[3]), x[1]))
    if args.max_tasks > 0 and len(tasks) > args.max_tasks:
        tasks = tasks[:args.max_tasks]
    print(f"R({args.s},{args.t}) n={args.n_min}..{args.n_max}: running top {len(tasks)} deduplicated tasks (V in [{args.min_vars},{args.max_vars}], sort={args.sort})", flush=True)

    solved = []
    unsat = 0
    timeout = 0
    t_start = time.monotonic()

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(solve_one_config, tk) for tk in tasks]
        for fut in as_completed(futs):
            status, gname, n, V, iters, cr, cb, uf, dt, sp = fut.result()
            if status == "SOLVED":
                solved.append((n, gname, sp))
                print(f"\n*** !!! SOLVED R({args.s},{args.t}) >= {n+1} (n={n}) [{gname}] V={V} iters={iters} cr={cr} cb={cb} {dt:.2f}s -> {sp} ***\n", flush=True)
                p1 = subprocess.run(["./ram3", "check", str(args.s), str(args.t), sp], capture_output=True, text=True)
                p2 = subprocess.run(["./verify_bk", str(args.s), str(args.t), sp], capture_output=True, text=True)
                print(f"    ram3 check: {p1.stdout.strip()}", flush=True)
                print(f"    verify_bk : {p2.stdout.strip()}", flush=True)
            elif status == "UNSAT":
                unsat += 1
                if unsat <= 20 or unsat % 25 == 0:
                    print(f"[UNSAT #{unsat:3d}] n={n:3d} {gname:36s} V={V:2d} it={iters:4d} cl=({cr},{cb}) {dt:.2f}s", flush=True)
            else:
                timeout += 1
                print(f"[TIME  #{timeout:3d}] n={n:3d} {gname:36s} V={V:2d} it={iters:4d} cl=({cr},{cb}) {dt:.1f}s", flush=True)

    print(f"SWEEP COMPLETE in {time.monotonic()-t_start:.1f}s: solved={len(solved)} unsat={unsat} timeout={timeout}", flush=True)
    for n, g, sp in solved:
        print(f"  WIN: R({args.s},{args.t}) >= {n+1} ({g}) -> {sp}")


if __name__ == "__main__":
    main()
