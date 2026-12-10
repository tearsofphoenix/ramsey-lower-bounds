#!/usr/bin/env python3
"""
verify.py — Standalone format-consistency, SHA-256, tightness, C-verifier,
and gluing-certificate harness covering all records in this repository.
Zero external dependencies (Python 3.10+ stdlib only).
"""
import hashlib
import os
import subprocess
import sys
from collections import Counter

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "verifiers"))
from verify_glue import verify_spec  # noqa: E402


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_all_sha256():
    wdir = os.path.join(ROOT, "witnesses")
    sums_path = os.path.join(wdir, "SHA256SUMS")
    print("=== Verifying SHA256SUMS across all witnesses & components ===")
    count = 0
    with open(sums_path, "r", encoding="ascii") as f:
        for line in f:
            parts = line.strip().split()
            if len(parts) != 2:
                continue
            expected, rel = parts
            fp = os.path.join(wdir, rel)
            got = sha256_file(fp)
            assert got == expected, f"SHA-256 mismatch for {rel}: got {got}, expected {expected}"
            print(f"  [SHA-256 OK] {rel}: {got}")
            count += 1
    assert count >= 15, f"Unexpectedly few SHA256SUMS entries ({count})"
    print(f"  => All {count} files match SHA256SUMS.\n")


def read_g6(path: str):
    s = open(path, "r", encoding="ascii").read().strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    b = [ord(c) - 63 for c in s]
    if b[0] < 63:
        n, idx = b[0], 1
    elif b[1] < 63:
        n, idx = (b[1] << 12) | (b[2] << 6) | b[3], 4
    else:
        raise ValueError("Unsupported graph6 size")
    bits = []
    for x in b[idx:]:
        for sh in range(5, -1, -1):
            bits.append((x >> sh) & 1)
    adj = [[0] * n for _ in range(n)]
    p = 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]:
                adj[i][j] = adj[j][i] = 1
            p += 1
    return n, adj


def read_adj(path: str):
    lines = [line.strip() for line in open(path, "r", encoding="ascii") if line.strip()]
    n = len(lines)
    adj = [[int(ch) for ch in row] for row in lines]
    assert all(len(row) == n for row in adj), "Non-square adjacency matrix"
    return n, adj


def read_edges(path: str, n: int):
    adj = [[0] * n for _ in range(n)]
    for line in open(path, "r", encoding="ascii"):
        line = line.strip()
        if not line:
            continue
        u, v = map(int, line.split())
        adj[u][v] = adj[v][u] = 1
    return adj


def check_clique(adj, vertices, color):
    for i in range(len(vertices)):
        for j in range(i + 1, len(vertices)):
            u, v = vertices[i], vertices[j]
            if adj[u][v] != color:
                return False
    return True


def verify_direct_witness(name: str, s: int, t: int, red_tight: list[int], blue_tight: list[int],
                          base_prefix: tuple[int, int] | None = None):
    wdir = os.path.join(ROOT, "witnesses")
    g6_path = os.path.join(wdir, f"{name}.g6")
    adj_path = os.path.join(wdir, f"{name}.adj.txt")
    edges_path = os.path.join(wdir, f"{name}.edges.txt")

    print(f"=== Verifying {name} for R({s}, {t}) ===")

    # 1. Cross-format identity
    n, adj = read_g6(g6_path)
    n2, adj2 = read_adj(adj_path)
    adj3 = read_edges(edges_path, n)
    assert n == n2 and adj == adj2 == adj3, "Format mismatch across .g6 / .adj.txt / .edges.txt"
    for i in range(n):
        assert adj[i][i] == 0, "Self-loop detected"
        for j in range(i + 1, n):
            assert adj[i][j] == adj[j][i], "Asymmetric adjacency matrix"
    edges = sum(sum(row) for row in adj) // 2
    degs = [sum(row) for row in adj]
    print(f"  [FORMAT OK] n={n}, edges={edges}, red_deg=[{min(degs)}..{max(degs)}], avg={sum(degs)/n:.3f}")

    # 2. Direct Python K_4 check (for s=4)
    if s == 4:
        mask = [0] * n
        for i in range(n):
            m = 0
            for j in range(n):
                if adj[i][j]:
                    m |= 1 << j
            mask[i] = m
        k3 = 0
        for i in range(n):
            for j in range(i + 1, n):
                if adj[i][j]:
                    cn = (mask[i] & mask[j]) >> (j + 1)
                    k3 += cn.bit_count()
                    tmp = cn
                    while tmp:
                        lsb = tmp & -tmp
                        k = lsb.bit_length() - 1 + j + 1
                        assert ((mask[i] & mask[j] & mask[k]) >> (k + 1)) == 0, "Red K4 found!"
                        tmp ^= lsb
        print(f"  [PY K4 OK]  red_K3={k3}, red_K4=0")

    # 3. Tightness witnesses
    assert len(red_tight) == s - 1 and check_clique(adj, red_tight, 1), "Invalid red tightness clique"
    assert len(blue_tight) == t - 1 and check_clique(adj, blue_tight, 0), "Invalid blue tightness clique"
    print(f"  [TIGHT OK]  omega(G) >= {s-1} on {red_tight}; alpha(G) >= {t-1} on {blue_tight}")

    # 4. Independent C exact verifiers
    vdir = os.path.join(ROOT, "verifiers")
    bbmc_exe = os.path.join(vdir, "verify_bbmc")
    ost_exe = os.path.join(vdir, "verify_ostergard")

    if base_prefix is None:
        for exe, label in [(bbmc_exe, "verify_bbmc"), (ost_exe, "verify_ostergard")]:
            res = subprocess.run([exe, str(s), str(t), g6_path], capture_output=True, text=True, check=True)
            line = res.stdout.strip()
            assert "VALID_RAMSEY_WITNESS" in line, f"{label} failed: {line}"
            print(f"  [C-VERIF OK] {label}: {line}")
    else:
        p, base_t = base_prefix
        res = subprocess.run(
            [bbmc_exe, str(s), str(t), g6_path, "--base-prefix", str(p), str(base_t)],
            capture_output=True, text=True, check=True,
        )
        line = res.stdout.strip()
        assert "VALID_RAMSEY_WITNESS" in line, f"verify_bbmc failed: {line}"
        print(f"  [C-VERIF OK] verify_bbmc --base-prefix {p} {base_t}: {line}")

    print(f"  => CERTIFIED: R({s}, {t}) >= {n + 1}\n")


def verify_glued_records():
    wdir = os.path.join(ROOT, "witnesses")
    vdir = os.path.join(ROOT, "verifiers")
    bbmc_exe = os.path.join(vdir, "verify_bbmc")
    ost_exe = os.path.join(vdir, "verify_ostergard")

    print("=== Verifying Glued Constructions & Small Components ===")
    # Cross-check small (k, 3) components with Östergård DP (zero coloring)
    for comp, s, t in [("components/H_R10_3_n37.g6", 10, 3), ("components/R9_3_n35_AE_c.g6", 9, 3)]:
        fp = os.path.join(wdir, comp)
        res = subprocess.run([ost_exe, str(s), str(t), fp], capture_output=True, text=True, check=True)
        line = res.stdout.strip()
        assert "VALID_RAMSEY_WITNESS" in line, f"verify_ostergard failed on {comp}: {line}"
        print(f"  [OSTERGARD OK] {comp}: {line}")

    for spec_name in ["R10_12_n858.spec.json", "R10_22_n2492.spec.json", "R21_10_n2468.spec.json"]:
        verify_spec(os.path.join(wdir, spec_name), bbmc_bin=bbmc_exe)
    print()


if __name__ == "__main__":
    verify_all_sha256()
    verify_direct_witness(
        "R4_17_n200",
        4,
        17,
        [0, 5, 44],
        [0, 1, 2, 8, 9, 13, 72, 101, 161, 165, 166, 173, 174, 175, 183, 185],
    )
    verify_direct_witness(
        "R4_21_n266",
        4,
        21,
        [0, 1, 2],
        [2, 24, 29, 40, 75, 92, 97, 119, 135, 162, 165, 181, 184, 218, 227, 230, 241, 255, 261, 265],
        base_prefix=(252, 19),
    )
    verify_glued_records()
    print("ALL 5 RAMSEY LOWER BOUND CERTIFICATES VERIFIED SUCCESSFULLY.")
