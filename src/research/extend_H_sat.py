import sys, time, ctypes
from pysat.solvers import Cadical195

def read_G(path):
    if path.startswith("paley:"):
        p = int(path.split(":")[1])
        qr = set((x * x) % p for x in range(1, p))
        adj = [0] * p
        for i in range(p):
            for j in range(p):
                if i != j and ((j - i) % p) in qr:
                    adj[i] |= 1 << j
        return p, adj
    s = open(path).read().strip()
    if s.startswith(">>graph6<<"): s = s[10:]
    idx = 4 if ord(s[0]) == 126 else 1
    n = ((ord(s[1])-63)<<12)|((ord(s[2])-63)<<6)|(ord(s[3])-63) if ord(s[0])==126 else ord(s[0])-63
    adj = [0]*n; bit=0; val=0
    for j in range(1, n):
        for i in range(j):
            if bit == 0: val = ord(s[idx]) - 63; idx += 1; bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i] |= 1 << j; adj[j] |= 1 << i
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

def find_cliques(adj, n, k, limit=200):
    # Find up to `limit` cliques of size k using simple bitmask DFS
    found = []
    def dfs(P, cur):
        if len(found) >= limit: return
        need = k - len(cur)
        if need == 0:
            found.append(tuple(cur))
            return
        if P.bit_count() < need: return
        while P.bit_count() >= need:
            lb = P & -P
            v = lb.bit_length() - 1
            P ^= lb
            dfs(P & adj[v], cur + [v])
            if len(found) >= limit: return
    dfs((1 << n) - 1, [])
    return found

def main():
    if len(sys.argv) < 8:
        print("Usage: extend_H_sat.py <G> <embG_csv> <k> <t> <n_H> <out_H.g6> <timeout_s>")
        sys.exit(1)
    g_path = sys.argv[1]
    embG = [int(x) for x in sys.argv[2].split(",") if x.strip()]
    k = int(sys.argv[3])
    t = int(sys.argv[4])
    nH = int(sys.argv[5])
    out_H = sys.argv[6]
    timeout = float(sys.argv[7])

    ng, adjG = read_G(g_path)
    m = len(embG)
    print(f"extend_H_sat: G={g_path}(n={ng}), |M|={m}, target H=({k},{t}) on nH={nH} -> total n={ng+nH+m} (bound >= {ng+nH+m+1})", flush=True)

    # Extract M adjacency on 0..m-1
    adjM = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if (adjG[embG[i]] >> embG[j]) & 1:
                adjM[i] |= 1 << j; adjM[j] |= 1 << i

    # Verify M has no K_{k-1} and no indep t-set
    assert len(find_cliques(adjM, m, k - 1, 1)) == 0, f"M has K_{k-1}!"
    nonM = [((1 << m) - 1) ^ adjM[i] ^ (1 << i) for i in range(m)]
    assert len(find_cliques(nonM, m, t, 1)) == 0, f"M has indep {t}-set!"

    # Map edge (i, j) (0 <= i < j < nH) -> var 1..nH*(nH-1)/2
    var = {}
    vid = 1
    for i in range(nH):
        for j in range(i + 1, nH):
            var[(i, j)] = vid
            vid += 1

    solver = Cadical195()
    # Fix M edges
    for i in range(m):
        for j in range(i + 1, m):
            if (adjM[i] >> j) & 1:
                solver.add_clause([var[(i, j)]])
            else:
                solver.add_clause([-var[(i, j)]])

    # Symmetry breaking on new vertices m..nH-1? Optional: leave free for fast SAT or order by degree/lex
    # Eager blue K_3 clauses if t == 3!
    if t == 3:
        for i in range(nH):
            for j in range(i + 1, nH):
                for l in range(j + 1, nH):
                    # Skip if all 3 in M (already verified)
                    if l < m: continue
                    solver.add_clause([var[(i, j)], var[(i, l)], var[(j, l)]])

    t0 = time.time()
    rounds = 0
    total_rcuts = 0
    total_bcuts = 0
    all_mask = (1 << nH) - 1

    while time.time() - t0 < timeout:
        rounds += 1
        sat = solver.solve()
        if not sat:
            print(f"UNSAT after {rounds} rounds ({total_rcuts} rcuts, {total_bcuts} bcuts) in {time.time()-t0:.2f}s!", flush=True)
            sys.exit(2)
        model = solver.get_model()
        pos = {lit for lit in model if lit > 0}
        adjH = [0] * nH
        for (i, j), v in var.items():
            if v in pos:
                adjH[i] |= 1 << j; adjH[j] |= 1 << i

        rc = find_cliques(adjH, nH, k, 200)
        bc = []
        if t > 3:
            nonH = [all_mask ^ adjH[i] ^ (1 << i) for i in range(nH)]
            bc = find_cliques(nonH, nH, t, 200)

        if not rc and not bc:
            # Double check both!
            nonH = [all_mask ^ adjH[i] ^ (1 << i) for i in range(nH)]
            assert len(find_cliques(adjH, nH, k, 1)) == 0
            assert len(find_cliques(nonH, nH, t, 1)) == 0
            print(f"\n*** BOOM!! FOUND ({k},{t})-GRAPH H ON nH={nH} CONTAINING M(|M|={m}) IN {time.time()-t0:.2f}s ({rounds} rounds)!! ***")
            print(f"*** WORLD RECORD: R({k}, s+{t}-1) >= {ng + nH + m + 1} (n = {ng} + {nH} + {m} = {ng+nH+m})!! ***", flush=True)
            write_g6(out_H, nH, adjH)
            sys.exit(0)

        for clq in rc:
            clause = [-var[(clq[a], clq[b])] for a in range(len(clq)) for b in range(a + 1, len(clq))]
            solver.add_clause(clause)
            total_rcuts += 1
        for clq in bc:
            clause = [var[(clq[a], clq[b])] for a in range(len(clq)) for b in range(a + 1, len(clq))]
            solver.add_clause(clause)
            total_bcuts += 1

        if rounds % 50 == 0:
            print(f"[r={rounds} {time.time()-t0:.1f}s] rcuts={total_rcuts} (this={len(rc)}) bcuts={total_bcuts} (this={len(bc)})", flush=True)

    print(f"Timeout after {timeout}s ({rounds} rounds, rcuts={total_rcuts}, bcuts={total_bcuts})")
    sys.exit(3)

if __name__ == "__main__":
    main()
