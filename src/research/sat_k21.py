import ctypes, time, sys
from pysat.solvers import Cadical195

lib = ctypes.CDLL("./libbbmc.so")
lib.find_indep_c.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int),
    ctypes.c_int,
    ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_int),
]
lib.find_indep_c.restype = ctypes.c_int

def read_g6(path):
    s = open(path).read().strip()
    if s.startswith(">>graph6<<"): s = s[10:]
    if ord(s[0]) != 126:
        n = ord(s[0]) - 63; idx = 1
    else:
        n = ((ord(s[1])-63)<<12) | ((ord(s[2])-63)<<6) | (ord(s[3])-63); idx = 4
    adj = [0]*n
    bit = 0; val = 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0: val = ord(s[idx]) - 63; idx += 1; bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return n, adj

def write_g6(path, n, adj):
    out = []
    if n <= 62: out.append(chr(n + 63))
    else:
        out.append(chr(126))
        out.append(chr(((n>>12)&63)+63))
        out.append(chr(((n>>6)&63)+63))
        out.append(chr((n&63)+63))
    bit = 5; cur = 0
    for j in range(1, n):
        for i in range(j):
            if (adj[i] >> j) & 1: cur |= 1 << bit
            if bit == 0: out.append(chr(cur + 63)); bit = 5; cur = 0
            else: bit -= 1
    if bit != 5: out.append(chr(cur + 63))
    open(path, "w").write("".join(out) + "\n")

def is_k4_free(n, adj):
    for u in range(n):
        m = adj[u] >> (u + 1)
        v = u + 1
        while m:
            lb = m & -m
            k = lb.bit_length() - 1
            vv = v + k
            cn = adj[u] & adj[vv]
            t = cn
            while t:
                lb2 = t & -t
                x = lb2.bit_length() - 1
                t ^= lb2
                if adj[x] & cn: return False
            m ^= lb
    return True

def add_tri_free_clauses(solver, var_base, fixed_mask, base_n, adj, base_edges, base_tris):
    # Variables are var_base + v for v in [0..base_n-1] (1-indexed)
    # fixed_mask: bitmask of vertices ALREADY in the set (from U or base)
    # 1. Single vertex v forbidden if N(v) & fixed_mask has an edge, OR if v already in fixed_mask
    forb = 0
    for v in range(base_n):
        if (fixed_mask >> v) & 1:
            # already fixed in set -> fix variable False (we handle fixed_mask separately)
            solver.add_clause([-(var_base + v)])
            forb |= 1 << v
            continue
        nf = adj[v] & fixed_mask
        bad = False
        t = nf
        while t:
            lb = t & -t; x = lb.bit_length() - 1; t ^= lb
            if adj[x] & nf:
                bad = True; break
        if bad:
            solver.add_clause([-(var_base + v)])
            forb |= 1 << v
    # 2. Pair (u, v) edge in base forbidden if N(u) & N(v) & fixed_mask != 0
    pair_cnt = 0
    for u, v in base_edges:
        if ((forb >> u) & 1) or ((forb >> v) & 1): continue
        if adj[u] & adj[v] & fixed_mask:
            solver.add_clause([-(var_base + u), -(var_base + v)])
            pair_cnt += 1
    # 3. Triangle (u, v, x) in base: at most 2
    tri_cnt = 0
    for u, v, x in base_tris:
        if ((forb >> u) & 1) or ((forb >> v) & 1) or ((forb >> x) & 1): continue
        solver.add_clause([-(var_base + u), -(var_base + v), -(var_base + x)])
        tri_cnt += 1
    return base_n - forb.bit_count(), pair_cnt, tri_cnt

def main():
    g6 = "runs/lazy_ext/K4_K21_k4me.g6"
    n, adj = read_g6(g6)
    base_n = 252
    print(f"Loaded {g6}: n={n}, k4_free={is_k4_free(n, adj)}")

    # Precompute base edges and triangles
    base_edges = []
    base_tris = []
    base_mask = (1 << base_n) - 1
    for u in range(base_n):
        nu = adj[u] & base_mask
        for v in range(u + 1, base_n):
            if (nu >> v) & 1:
                base_edges.append((u, v))
                cn = nu & adj[v] & base_mask
                t = cn >> (v + 1)
                while t:
                    lb = t & -t
                    x = v + 1 + lb.bit_length() - 1
                    t ^= lb
                    base_tris.append((u, v, x))
    print(f"Base: {len(base_edges)} edges, {len(base_tris)} triangles")

    # Flat adj matrix for base (for C BBMC)
    adj_flat = (ctypes.c_uint8 * (base_n * base_n))()
    for u in range(base_n):
        for v in range(base_n):
            if (adj[u] >> v) & 1:
                adj_flat[u * base_n + v] = 1

    # S_U = {253, 254, 256, 259, 260, 262, 252, 261}
    su_list = [253, 254, 256, 259, 260, 262, 252, 261]
    su_mask = 0
    for u in su_list: su_mask |= 1 << u

    # Check S_U is triangle-free
    for u in su_list:
        nu = adj[u] & su_mask
        t = nu
        while t:
            lb = t & -t; x = lb.bit_length() - 1; t ^= lb
            assert (adj[x] & nu) == 0, f"Triangle in S_U: {u},{x}"

    uA = 257
    uB = 263
    assert ((adj[uA] >> uB) & 1) == 0
    assert ((su_mask >> uA) & 1) == 0
    assert ((su_mask >> uB) & 1) == 0

    # Variables:
    # s_v: 1 .. base_n          (v in S_base)
    # a_v: base_n+1 .. 2*base_n (edge (257, v))
    # b_v: 2*base_n+1 .. 3*base_n (edge (263, v))
    S0 = 1
    A0 = base_n + 1
    B0 = 2 * base_n + 1

    solver = Cadical195()
    cS = add_tri_free_clauses(solver, S0, su_mask, base_n, adj, base_edges, base_tris)
    cA = add_tri_free_clauses(solver, A0, adj[uA], base_n, adj, base_edges, base_tris)
    cB = add_tri_free_clauses(solver, B0, adj[uB], base_n, adj, base_edges, base_tris)
    print(f"Clauses added: S(avail={cS[0]}, p={cS[1]}, t={cS[2]}), A(avail={cA[0]}, p={cA[1]}, t={cA[2]}), B(avail={cB[0]}, p={cB[1]}, t={cB[2]})")

    # Already covered in base by N_0(257) or N_0(263)
    fixed_cov = (adj[uA] | adj[uB]) & base_mask
    print(f"Base vertices already covered by N0(257)|N0(263): {fixed_cov.bit_count()}")

    # Also add symmetry/helper: prefer setting vars True? CaDiCaL doesn't need it, or we can seed with greedy!
    t0 = time.time()
    cuts = 0
    best_B = 999
    wit_buf = (ctypes.c_int * 32)()
    verts_buf = (ctypes.c_int * base_n)()

    while True:
        sat = solver.solve()
        if not sat:
            print(f"UNSAT after {cuts} cuts in {time.time()-t0:.2f}s! (No +1 extension for this fixed S_U / (257,263))")
            break
        model = solver.get_model()
        # Extract S, A, B
        S_set = [v for v in range(base_n) if model[S0 + v - 1] > 0]
        A_set = [v for v in range(base_n) if model[A0 + v - 1] > 0]
        B_set = [v for v in range(base_n) if model[B0 + v - 1] > 0]
        cov = fixed_cov
        for v in S_set: cov |= 1 << v
        for v in A_set: cov |= 1 << v
        for v in B_set: cov |= 1 << v

        # Remaining uncovered vertices in base
        vn = 0
        for v in range(base_n):
            if not ((cov >> v) & 1):
                verts_buf[vn] = v
                vn += 1
        if vn < best_B:
            best_B = vn
            print(f"[cut {cuts:4d} {time.time()-t0:6.1f}s] NEW MIN |B|={vn} (|S|={len(S_set)}, |A|={len(A_set)}, |B_e|={len(B_set)})", flush=True)

        # Find independent 18-set in B!
        res = lib.find_indep_c(base_n, adj_flat, vn, verts_buf, 18, 0, wit_buf)
        if res == 0:
            print(f"\n*** BOOM!! WORLD RECORD R(4, 21) >= 266 (n=265) FOUND AT CUT {cuts} IN {time.time()-t0:.2f}s!! ***")
            print(f"|B|={vn}, |S_base|={len(S_set)}, |A_base|={len(A_set)}, |B_base|={len(B_set)}")
            # Build full 265-vertex graph!
            new_adj = list(adj) + [0]
            for v in A_set:
                new_adj[uA] |= 1 << v
                new_adj[v] |= 1 << uA
            for v in B_set:
                new_adj[uB] |= 1 << v
                new_adj[v] |= 1 << uB
            w = n
            for u in su_list:
                new_adj[w] |= 1 << u
                new_adj[u] |= 1 << w
            for v in S_set:
                new_adj[w] |= 1 << v
                new_adj[v] |= 1 << w
            ok_k4 = is_k4_free(n + 1, new_adj)
            print(f"Full 265-vertex graph K4-free check: {ok_k4}")
            assert ok_k4
            out_path = "runs/lazy_ext/R4_21_n265_sat.g6"
            write_g6(out_path, n + 1, new_adj)
            print(f"Saved witness to {out_path}")
            break

        # Add lazy cut: at least one vertex in wit_buf[0..17] must be covered by S, A, or B!
        # Wait: add MULTIPLE disjoint/random cuts per SAT call? No, first add this cut AND greedily find more in B!
        clause = []
        W = [wit_buf[i] for i in range(18)]
        for v in W:
            clause.append(S0 + v)
            clause.append(A0 + v)
            clause.append(B0 + v)
        solver.add_clause(clause)
        cuts += 1
        if cuts % 200 == 0:
            print(f"[cut {cuts:4d} {time.time()-t0:6.1f}s] |B|={vn} (best={best_B}) |S|={len(S_set)} |A|={len(A_set)} |Be|={len(B_set)}", flush=True)

if __name__ == "__main__":
    main()
