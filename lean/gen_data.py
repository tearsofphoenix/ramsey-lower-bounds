#!/usr/bin/env python3
"""Regenerate Ramsey417/Data.lean from witnesses/R4_17_n200.g6 (stdlib only)."""
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def read_g6(path):
    s = open(path, encoding="ascii").read().strip()
    b = [ord(c) - 63 for c in s]
    if b[0] < 63:
        n, idx = b[0], 1
    else:
        n, idx = (b[1] << 12) | (b[2] << 6) | b[3], 4
    bits = [(x >> sh) & 1 for x in b[idx:] for sh in range(5, -1, -1)]
    masks, p = [0] * n, 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
            p += 1
    return masks


masks = read_g6(os.path.join(ROOT, "witnesses", "R4_17_n200.g6"))
with open(os.path.join(ROOT, "lean", "Ramsey417", "Data.lean"), "w") as f:
    f.write("/-! Auto-generated from `witnesses/R4_17_n200.g6` by `lean/gen_data.py`.\n")
    f.write("Entry `i` is the red-neighbourhood bitmask of vertex `i`: bit `j` is set iff `ij` is an edge. -/\n\n")
    f.write("namespace Ramsey417\n\n/-- Red adjacency bitmasks of the 200-vertex witness graph `G₂₀₀`. -/\n")
    f.write("def witnessMasks : Array Nat := #[\n")
    f.write(",\n".join(f"  {m}" for m in masks))
    f.write("]\n\nend Ramsey417\n")
