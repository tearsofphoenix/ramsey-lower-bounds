#!/usr/bin/env python3
"""lns_sat.py — Vertex-LNS CEGAR SAT Endgame Cracker (pure stdlib + pysat)."""
import ctypes, os, sys, time, argparse
from pysat.solvers import Cadical195

LIB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "liblns_oracle.dylib")
lib = ctypes.CDLL(LIB_PATH)
lib.lns_set_graph.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_int), ctypes.c_int,
]
lib.lns_update_edges.argtypes = [
    ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_int,
]
lib.lns_find_cliques.argtypes = [
    ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.c_int,
    ctypes.POINTER(ctypes.c_int), ctypes.c_int,
]
lib.lns_find_cliques.restype = ctypes.c_int
lib.lns_check_full.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.c_int]
lib.lns_check_full.restype = ctypes.c_int


def read_g6(path):
    s = open(path).read().strip()
    p = [ord(c) for c in s]
    if p[0] == 126:
        n = ((p[1] - 63) << 12) | ((p[2] - 63) << 6) | (p[3] - 63)
        idx = 4
    else:
        n = p[0] - 63
        idx = 1
    adj = [[0] * n for _ in range(n)]
    bit = 0
    byte = 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                byte = p[idx] - 63
                idx += 1
                bit = 6
            bit -= 1
            if (byte >> bit) & 1:
                adj[i][j] = 1
                adj[j][i] = 1
    return n, adj


def write_g6(path, n, adj):
    out = []
    if n <= 62:
        out.append(chr(n + 63))
    else:
        out.extend([chr(126), chr(((n >> 12) & 63) + 63), chr(((n >> 6) & 63) + 63), chr((n & 63) + 63)])
    byte = 0
    bit = 0
    for j in range(1, n):
        for i in range(j):
            byte = (byte << 1) | int(adj[i][j])
            bit += 1
            if bit == 6:
                out.append(chr(byte + 63))
                byte = 0
                bit = 0
    if bit:
        out.append(chr((byte << (6 - bit)) + 63))
    with open(path, "w") as f:
        f.write("".join(out) + "\n")


def solve_lns(s, t, path, free_verts, timeout=30.0, out_path=None, pre_k4=True, verbose=True):
    n, adj = read_g6(path)
    free_verts = sorted(set(free_verts))
    free_set = set(free_verts)
    nfree = len(free_verts)

    edge_to_var = {}
    u_list, v_list, init_vals = [], [], []
    for i in range(n):
        for j in range(i + 1, n):
            if i in free_set or j in free_set:
                vid = len(u_list) + 1
                edge_to_var[(i, j)] = vid
                u_list.append(i)
                v_list.append(j)
                init_vals.append(int(adj[i][j]))

    M = len(u_list)
    u_arr = (ctypes.c_int * M)(*u_list)
    v_arr = (ctypes.c_int * M)(*v_list)
    c_arr = (ctypes.c_uint8 * M)(*init_vals)
    fv_arr = (ctypes.c_int * max(1, nfree))(*free_verts)

    # Verify fixed core (V \ F) is completely (s, t)-free
    fixed_verts = [v for v in range(n) if v not in free_set]
    nc = len(fixed_verts)
    sub_flat = (ctypes.c_uint8 * (nc * nc))()
    for ri, a in enumerate(fixed_verts):
        row = adj[a]
        base = ri * nc
        for ci, b in enumerate(fixed_verts):
            if row[b]:
                sub_flat[base + ci] = 1
    empty_fv = (ctypes.c_int * 1)(0)
    lib.lns_set_graph(nc, s, t, sub_flat, empty_fv, 0)
    chk_buf = (ctypes.c_int * (max(s, t) * 4))()
    cr_core = lib.lns_check_full(0, chk_buf, 1)
    cb_core = lib.lns_check_full(1, chk_buf, 1)
    if cr_core > 0 or cb_core > 0:
        if verbose:
            print(f"SKIP free={free_verts}: fixed core already has R={cr_core} B={cb_core}", flush=True)
        return "CORE_BAD", 0.0

    # Set full graph in oracle
    full_flat = (ctypes.c_uint8 * (n * n))()
    for a in range(n):
        row = adj[a]
        base = a * n
        for b in range(n):
            if row[b]:
                full_flat[base + b] = 1
    lib.lns_set_graph(n, s, t, full_flat, fv_arr, nfree)

    solver = Cadical195()
    phases = [vid if init_vals[vid - 1] == 1 else -vid for vid in range(1, M + 1)]
    solver.set_phases(phases)

    # Pre-encode all 1-free-vertex red K_4 clauses if s == 4
    pre_clauses = 0
    if pre_k4 and s == 4:
        fixed_adj_bits = [0] * n
        for a in fixed_verts:
            m_bits = 0
            row = adj[a]
            for b in fixed_verts:
                if b > a and row[b]:
                    m_bits |= (1 << b)
            fixed_adj_bits[a] = m_bits
        tris = []
        for a in fixed_verts:
            bm = fixed_adj_bits[a]
            while bm:
                lb = bm & -bm
                b = lb.bit_length() - 1
                bm ^= lb
                cm = bm & fixed_adj_bits[b]
                while cm:
                    lc = cm & -cm
                    c = lc.bit_length() - 1
                    cm ^= lc
                    tris.append((a, b, c))
        for fv in free_verts:
            for (a, b, c) in tris:
                v1 = edge_to_var[(fv, a) if fv < a else (a, fv)]
                v2 = edge_to_var[(fv, b) if fv < b else (b, fv)]
                v3 = edge_to_var[(fv, c) if fv < c else (c, fv)]
                solver.add_clause([-v1, -v2, -v3])
                pre_clauses += 1

    t0 = time.time()
    buf_r = (ctypes.c_int * (s * 128))()
    buf_b = (ctypes.c_int * (t * 128))()
    iters = 0
    cl_r = 0
    cl_b = 0

    # Warm-start phases to current graph coloring so CaDiCaL starts near our low-conflict state
    warm_lits = [(i + 1) if adj[u_list[i]][v_list[i]] == 1 else -(i + 1) for i in range(M)]
    try:
        solver.set_phases(warm_lits)
    except Exception:
        pass

    # Pre-seed initial blue cliques from the starting graph
    nb0 = lib.lns_find_cliques(1, fv_arr, nfree, buf_b, 128)
    for idx in range(nb0):
        base = idx * t
        verts = [buf_b[base + q] for q in range(t)]
        cl = []
        for a_i in range(t):
            va = verts[a_i]
            for b_i in range(a_i + 1, t):
                vb = verts[b_i]
                vid = edge_to_var.get((va, vb) if va < vb else (vb, va))
                if vid is not None:
                    cl.append(vid)
        if cl:
            solver.add_clause(cl)
            cl_b += 1

    while True:
        el = time.time() - t0
        if el >= timeout:
            solver.delete()
            if verbose:
                print(f"TIMEOUT free={free_verts} M={M} pre={pre_clauses} it={iters} cl=({cl_r},{cl_b}) {el:.2f}s", flush=True)
            return "TIMEOUT", el

        ok = solver.solve()
        if not ok:
            el = time.time() - t0
            solver.delete()
            if verbose:
                print(f"UNSAT   free={free_verts} M={M} pre={pre_clauses} it={iters} cl=({cl_r},{cl_b}) {el:.2f}s", flush=True)
            return "UNSAT", el

        iters += 1
        model = solver.get_model()
        for i in range(M):
            c_arr[i] = 1 if model[i] > 0 else 0

        lib.lns_update_edges(u_arr, v_arr, c_arr, M)
        nr = lib.lns_find_cliques(0, fv_arr, nfree, buf_r, 96)
        nb = lib.lns_find_cliques(1, fv_arr, nfree, buf_b, 96)

        if nr == 0 and nb == 0:
            fr = lib.lns_check_full(0, buf_r, 1)
            fb = lib.lns_check_full(1, buf_b, 1)
            if fr == 0 and fb == 0:
                el = time.time() - t0
                for i in range(M):
                    u, v, val = u_list[i], v_list[i], int(c_arr[i])
                    adj[u][v] = val
                    adj[v][u] = val
                if out_path:
                    write_g6(out_path, n, adj)
                solver.delete()
                print(f"*** SOLVED!! R({s},{t}) >= {n+1} free={free_verts} M={M} it={iters} cl=({cl_r},{cl_b}) {el:.2f}s -> {out_path} ***", flush=True)
                return "SAT", el
            else:
                nr, nb = fr, fb

        r_clauses = []
        for idx in range(nr):
            base = idx * s
            verts = [buf_r[base + q] for q in range(s)]
            cl = []
            for a_i in range(s):
                va = verts[a_i]
                for b_i in range(a_i + 1, s):
                    vb = verts[b_i]
                    vid = edge_to_var.get((va, vb) if va < vb else (vb, va))
                    if vid is not None:
                        cl.append(-vid)
            if cl:
                r_clauses.append(cl)
        r_clauses.sort(key=len)
        seen = set()
        added_r = 0
        for cl in r_clauses:
            t_cl = tuple(sorted(cl))
            if t_cl in seen:
                continue
            seen.add(t_cl)
            solver.add_clause(cl)
            cl_r += 1
            added_r += 1
            if added_r >= 48:
                break

        b_clauses = []
        for idx in range(nb):
            base = idx * t
            verts = [buf_b[base + q] for q in range(t)]
            cl = []
            for a_i in range(t):
                va = verts[a_i]
                for b_i in range(a_i + 1, t):
                    vb = verts[b_i]
                    vid = edge_to_var.get((va, vb) if va < vb else (vb, va))
                    if vid is not None:
                        cl.append(vid)
            if cl:
                b_clauses.append(cl)
        b_clauses.sort(key=len)
        seen_b = set()
        added_b = 0
        for cl in b_clauses:
            t_cl = tuple(sorted(cl))
            if t_cl in seen_b:
                continue
            seen_b.add(t_cl)
            solver.add_clause(cl)
            cl_b += 1
            added_b += 1
            if added_b >= 64:
                break

        if verbose and (iters % 25 == 0):
            print(f"  [LNS] free={free_verts} it={iters} nr={nr} nb={nb} cl=({cl_r},{cl_b}) {time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("s", type=int)
    ap.add_argument("t", type=int)
    ap.add_argument("graph")
    ap.add_argument("--free", required=True, help="Comma-separated free vertex indices")
    ap.add_argument("--timeout", type=float, default=30.0)
    ap.add_argument("--out", default=None)
    ap.add_argument("--no-pre", action="store_true")
    args = ap.parse_args()
    fvs = [int(x) for x in args.free.split(",") if x.strip()]
    status, _ = solve_lns(args.s, args.t, args.graph, fvs, timeout=args.timeout, out_path=args.out, pre_k4=not args.no_pre)
    sys.exit(0 if status == "SAT" else 2)

