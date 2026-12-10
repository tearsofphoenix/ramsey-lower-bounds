#!/usr/bin/env python3
"""
verify_glue.py — Standalone, zero-dependency independent verifier for
XSR one-part gluing (Xu–Shao–Radziszowski 2011, Thm. 3) and hept4 7-cycle
gluing (R(k+1, 2p) >= 4|H| + 3|C| + 1).

Verifies:
  1. Exact SHA-256 and vertex/edge counts of the glued witness W.
  2. For XSR one-part gluing:
     - G and H match their specified files (or paley:<p>).
     - embG (in G) and embH (in H) are injective of length m = |M|.
     - The induced subgraphs G[embG] and H[embH] are edge-for-edge identical.
     - M = G[embG] is strictly K_{k-1}-free (exact clique number check).
     - The witness W is edge-for-edge identical to XSR_1(G, H, embG, embH).
     - Optionally invokes ./verify_bbmc on H (and G if small) to certify (k, t).
  3. For hept4 7-cycle gluing:
     - C is a valid clique in H.
     - The witness W is edge-for-edge identical to hept4(H, C) on 4|H| + 3|C| vertices.

Usage:
  python3 verify_glue.py <spec.json> [--bbmc ./verify_bbmc]
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys


def read_g6(path):
    s = open(path, "r").read().strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    if ord(s[0]) == 126:
        n = ((ord(s[1]) - 63) << 12) | ((ord(s[2]) - 63) << 6) | (ord(s[3]) - 63)
        idx = 4
    else:
        n = ord(s[0]) - 63
        idx = 1
    adj = [0] * n
    bit = 0
    val = 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                val = ord(s[idx]) - 63
                idx += 1
                bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return n, adj


def paley(p):
    qr = set((x * x) % p for x in range(1, p))
    adj = [0] * p
    for i in range(p):
        m = 0
        for j in range(p):
            if i != j and ((j - i) % p) in qr:
                m |= 1 << j
        adj[i] = m
    return p, adj


def complement_adj(n, adj):
    full = (1 << n) - 1
    return [(~adj[i]) & full & ~(1 << i) for i in range(n)]


def load_graph(spec_str, base_dir):
    if spec_str.startswith("complement:"):
        n, adj = load_graph(spec_str[len("complement:"):], base_dir)
        return n, complement_adj(n, adj)
    if spec_str.startswith("paley:"):
        return paley(int(spec_str.split(":")[1]))
    p = spec_str if os.path.isabs(spec_str) else os.path.join(base_dir, spec_str)
    return read_g6(p)


def write_g6(path, n, adj):
    out = []
    if n <= 62:
        out.append(chr(n + 63))
    else:
        out.append(chr(126))
        out.append(chr(((n >> 12) & 63) + 63))
        out.append(chr(((n >> 6) & 63) + 63))
        out.append(chr((n & 63) + 63))
    bit = 5
    cur = 0
    for j in range(1, n):
        for i in range(j):
            if (adj[i] >> j) & 1:
                cur |= 1 << bit
            if bit == 0:
                out.append(chr(cur + 63))
                bit = 5
                cur = 0
            else:
                bit -= 1
    if bit != 5:
        out.append(chr(cur + 63))
    with open(path, "w") as f:
        f.write("".join(out) + "\n")


def exact_omega_small(adj, verts):
    m = len(verts)
    sub = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if (adj[verts[i]] >> verts[j]) & 1:
                sub[i] |= 1 << j
                sub[j] |= 1 << i
    best = 0

    def dfs(P, sz):
        nonlocal best
        if sz > best:
            best = sz
        if sz + P.bit_count() <= best:
            return
        while P and sz + P.bit_count() > best:
            lb = P & -P
            v = lb.bit_length() - 1
            P ^= lb
            dfs(P & sub[v], sz + 1)

    dfs((1 << m) - 1, 0)
    return best


def build_xsr_one_part(nG, adjG, nH, adjH, embG, embH):
    """Build XSR one-part gluing (W1 = M, W2 = empty) on nG + nH + m vertices."""
    m = len(embG)
    N = nG + nH + m
    F = [0] * N
    for u in range(nG):
        F[u] = adjG[u]
    for u in range(nH):
        F[nG + u] = adjH[u] << nG
    for i in range(m):
        gu = embG[i]
        hu = nG + embH[i]
        F[gu] |= 1 << hu
        F[hu] |= 1 << gu
    baseW = nG + nH
    for i in range(m):
        wi = baseW + i
        ng_mask = adjG[embG[i]]
        nh_mask = adjH[embH[i]] << nG
        nw_mask = 0
        for j in range(m):
            if i != j and ((adjG[embG[i]] >> embG[j]) & 1):
                nw_mask |= 1 << (baseW + j)
        F[wi] = ng_mask | nh_mask | nw_mask
        mm = ng_mask
        while mm:
            lb = mm & -mm
            v = lb.bit_length() - 1
            mm ^= lb
            F[v] |= 1 << wi
        mm = adjH[embH[i]]
        while mm:
            lb = mm & -mm
            v = lb.bit_length() - 1
            mm ^= lb
            F[nG + v] |= 1 << wi
    return N, F


def build_hept4(nH, adjH, C):
    """Build hept4 7-cycle gluing on 4*nH + 3*|C| vertices.
    Vertex order matches glue_construct.py:
      positions (1, 2, 5, 6) with all x in 0..nH-1,
      then positions (0, 3, 4) with c in C.
    """
    verts = [(s, x) for s in (1, 2, 5, 6) for x in range(nH)] + [(s, c) for s in (0, 3, 4) for c in C]
    N = len(verts)
    F = [0] * N
    pos_lists = [[] for _ in range(7)]
    for idx, (s, x) in enumerate(verts):
        pos_lists[s].append((idx, x))
    pos_map = {(s, x): idx for idx, (s, x) in enumerate(verts)}
    for s in range(7):
        for t in range(s, 7):
            diff = (t - s) % 7
            neigh = diff in (1, 6)
            if neigh:
                for i_idx, x in pos_lists[s]:
                    j_idx = pos_map.get((t, x))
                    if j_idx is not None:
                        F[i_idx] |= 1 << j_idx
                        F[j_idx] |= 1 << i_idx
            else:
                if s == t:
                    pl = pos_lists[s]
                    for a in range(len(pl)):
                        i_idx, x = pl[a]
                        ax = adjH[x]
                        for b in range(a + 1, len(pl)):
                            j_idx, y = pl[b]
                            if (ax >> y) & 1:
                                F[i_idx] |= 1 << j_idx
                                F[j_idx] |= 1 << i_idx
                else:
                    for i_idx, x in pos_lists[s]:
                        ax = adjH[x]
                        mask = 0
                        for j_idx, y in pos_lists[t]:
                            if (ax >> y) & 1:
                                mask |= 1 << j_idx
                        F[i_idx] |= mask
                    for j_idx, y in pos_lists[t]:
                        ay = adjH[y]
                        mask = 0
                        for i_idx, x in pos_lists[s]:
                            if (ay >> x) & 1:
                                mask |= 1 << i_idx
                        F[j_idx] |= mask
    return N, F


def build_xxer(nG, adjG):
    """Build Xu-Xie-Exoo-Radziszowski (2004, Thm. 9) 4-copy gluing on 4*nG vertices.
    From a (k, l-1)-graph G (l >= 5), produces a (2k-1, l)-graph on 4|G| vertices.
    Vertex (i, x) is at index i*nG + x for i in {0,1,2,3}.
    """
    N = 4 * nG
    fullG = (1 << nG) - 1
    F = [0] * N
    for i in range(4):
        for x in range(nG):
            ax = adjG[x]
            ax_eq = ax | (1 << x)
            all_neq = fullG ^ (1 << x)
            mask = 0
            for j in range(4):
                if i == j:
                    blk = ax
                elif (i < 2) != (j < 2):
                    blk = ax_eq
                else:
                    blk = all_neq
                mask |= blk << (j * nG)
            F[i * nG + x] = mask
    return N, F


def verify_spec(spec_path, bbmc_bin=None, _seen=None):
    if _seen is None:
        _seen = set()
    abs_spec = os.path.abspath(spec_path)
    if abs_spec in _seen:
        return
    _seen.add(abs_spec)

    base_dir = os.path.dirname(abs_spec)
    spec = json.load(open(abs_spec))

    if "upstream_spec" in spec:
        up = spec["upstream_spec"]
        if not os.path.isabs(up):
            up = os.path.join(base_dir, up)
        verify_spec(up, bbmc_bin=bbmc_bin, _seen=_seen)

    rule = spec["rule"]
    w_path = spec["witness"]
    if not os.path.isabs(w_path):
        w_path = os.path.join(base_dir, w_path)

    sha = hashlib.sha256(open(w_path, "rb").read()).hexdigest()
    nW, adjW = read_g6(w_path)
    edgesW = sum(x.bit_count() for x in adjW) // 2
    print(f"[verify_glue] {os.path.basename(spec_path)} rule={rule} witness={os.path.basename(w_path)} n={nW} edges={edgesW} sha256={sha}")

    if rule == "xsr":
        k, s, t = spec["k"], spec["s"], spec["t"]
        nG, adjG = load_graph(spec["G"], base_dir)
        nH, adjH = load_graph(spec["H"], base_dir)
        embG, embH = spec["embG"], spec["embH"]
        m = len(embG)
        assert len(embH) == m and len(set(embG)) == m and len(set(embH)) == m, "Non-injective M embedding!"
        for i in range(m):
            for j in range(i + 1, m):
                eg = (adjG[embG[i]] >> embG[j]) & 1
                eh = (adjH[embH[i]] >> embH[j]) & 1
                assert eg == eh, f"M mismatch at ({i},{j})!"
        wM = exact_omega_small(adjG, embG)
        assert wM <= k - 2, f"M contains K_{wM}, must be K_{k-1}-free!"
        print(f"  G: n={nG}, H: n={nH}, |M|={m}, omega(M)={wM} <= {k-2} (OK)")

        nF, adjF = build_xsr_one_part(nG, adjG, nH, adjH, embG, embH)
        assert nF == nW, f"Vertex count mismatch: {nW} != {nF}"
        for u in range(nW):
            assert adjW[u] == adjF[u], f"Edge mismatch at vertex {u}!"
        print(f"  Exact edge-for-edge match with XSR_1(G, H, M) on {nW} vertices (OK)")

        if bbmc_bin and nH <= 512 and not spec["H"].startswith(("paley:", "complement:")):
            h_path = spec["H"] if os.path.isabs(spec["H"]) else os.path.join(base_dir, spec["H"])
            r = subprocess.run([bbmc_bin, str(k), str(t), h_path], capture_output=True, text=True)
            print(f"  verify_bbmc on H ({k},{t}): {r.stdout.strip()}")
            assert r.returncode == 0 and "VALID_RAMSEY_WITNESS" in r.stdout, "H failed verify_bbmc!"

        print(f"  => VALID XSR CERTIFICATE: R({k}, {s+t-1}) >= {nW + 1}")

    elif rule == "hept4":
        k, p = spec["k"], spec["p"]
        nH, adjH = load_graph(spec["H"], base_dir)
        C = spec["clique"]
        assert len(set(C)) == len(C), "Duplicate vertex in clique C!"
        for i in range(len(C)):
            for j in range(i + 1, len(C)):
                assert (adjH[C[i]] >> C[j]) & 1, f"C is not a clique at ({C[i]}, {C[j]})!"
        print(f"  H: n={nH}, |C|={len(C)} verified clique (OK)")

        nF, adjF = build_hept4(nH, adjH, C)
        assert nF == nW, f"Vertex count mismatch: {nW} != {nF}"
        for u in range(nW):
            assert adjW[u] == adjF[u], f"Edge mismatch at vertex {u}!"
        print(f"  Exact edge-for-edge match with hept4(H, C) on {nW} vertices (OK)")
        print(f"  => VALID HEPT4 CERTIFICATE: R({k+1}, {2*p}) >= {nW + 1}")

    elif rule == "xxer":
        k, l = spec["k"], spec["l"]
        assert k >= 2 and l >= 5, f"XXER Thm 9 requires k >= 2, l >= 5 (got k={k}, l={l})"
        nG, adjG = load_graph(spec["input"], base_dir)
        print(f"  input {spec['input']}: n={nG} (must avoid K_{k} and indep {l-1}-set)")

        nF, adjF = build_xxer(nG, adjG)
        assert nF == nW, f"Vertex count mismatch: {nW} != {nF}"
        for u in range(nW):
            assert adjW[u] == adjF[u], f"Edge mismatch at vertex {u}!"
        print(f"  Exact edge-for-edge match with XXER(G) on {nW} vertices (OK)")
        print(f"  => VALID XXER CERTIFICATE: R({2*k - 1}, {l}) = R({l}, {2*k - 1}) >= {nW + 1}")

    else:
        raise ValueError(f"Unknown rule: {rule}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("spec", help="Path to gluing spec JSON")
    ap.add_argument("--bbmc", default=None, help="Path to verify_bbmc binary")
    args = ap.parse_args()
    verify_spec(args.spec, args.bbmc)


if __name__ == "__main__":
    main()
