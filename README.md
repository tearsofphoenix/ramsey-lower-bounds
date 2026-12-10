# Classical Ramsey Number Lower Bounds

Verified witness graphs, independent zero-symmetry verifiers, search code, and arXiv preprint establishing new classical two-color Ramsey lower bounds.

## Records

| Ramsey Bound | Prior Best Known | Witness (`n`) | Formats | SHA-256 (`.g6`) | Certificate |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **`R(4, 17) >= 201`** | `200` (Liang–Wu–Xu–Su, as listed in Radziszowski DS1.18) | `n = 200` | [`.g6`](witnesses/R4_17_n200.g6) · [`.adj.txt`](witnesses/R4_17_n200.adj.txt) · [`.edges.txt`](witnesses/R4_17_n200.edges.txt) | `b8bda38b7143cd989c4c4927b67257da8436fc93bdeb821cfd187cd1c514291b` | [`R4_17_n200_CERT.md`](certificates/R4_17_n200_CERT.md) |

## One-Command Independent Verification

Zero symmetry assumptions are used. All verifiers inspect the raw 200-vertex graph directly:

```bash
make verify
```

This compiles two algorithmically distinct C exact clique verifiers—**BBMC greedy sequential-coloring branch-and-bound** (`verifiers/verify_bbmc.c`) and **Östergård's (2002) bottom-up dynamic-programming max-clique algorithm** (`verifiers/verify_ostergard.c`, using zero graph coloring)—and runs `verifiers/verify.py`, which checks:

1. Exact SHA-256 digests against [`witnesses/SHA256SUMS`](witnesses/SHA256SUMS);
2. Bit-for-bit identity across `.g6`, `.adj.txt`, and `.edges.txt`;
3. Direct Python `K_4`-freeness and triangle count (`20,462`);
4. Explicit tightness witnesses (`ω(G) = 3` and `α(G) = 16`);
5. Independent full-graph exact verification via both `verify_bbmc` and `verify_ostergard`.

The witness was also checked with the Cliquer library (through `python-igraph`, giving `α = 16`), with `ramsey-kit`, and with `jamesal1/ramsey_records/checkers/check.c`. See [`certificates/R4_17_n200_CERT.md`](certificates/R4_17_n200_CERT.md).

## Lean 4 Formal Proof

[`lean/`](lean/) contains a self-contained Lean 4 proof (no Mathlib) of

```lean
theorem Ramsey417.ramsey_4_17_ge_201 : ∃ A : Fin 200 → Fin 200 → Bool, RamseyWitness 200 4 17 A
```

The soundness of the clique checker is proved in Lean. The runs of the checker on the witness use `native_decide`, so they also trust the Lean compiler. See [`lean/README.md`](lean/README.md) for the trusted base.

```bash
make lean   # about 4 minutes
```

## Method Summary ("Reverse Thin-and-Heal")

1. **Reverse Vertex Thinning (`src/thin.c`)**: Starting from the 211-vertex `K_4`-free `R(4, 18) >= 212` witness `K4_K18_n211.g6` (J. Allen, `jamesal1/ramsey_records`, Dec 2026), we greedily delete 11 vertices maximizing coverage of blue `K_17` cliques down to `n = 200`. This gives an initial graph with `red_K4 = 0` and `blue_K17 = 568`. Its red degrees lie in `39..55`, with 198 of the 200 vertices in `48..55`. Rerunning `src/thin 17 200 K4_K18_n211.g6 out.g6` on the public seed gives the same count of 568.
2. **Exact-Obstruction BBMC Tabu Search (`src/tabu_ram4.c`)**: Combining incremental BBMC exact clique counting with exact blocking-clique 2/3-flip moves (`try_exact_obstruction`), low-degree neutral rebalancing, and mild-rewind rewiring, conflicts went `568 -> 24 -> 10 -> 1 -> 0` on an Apple M4 Pro. The final witness differs from the thinned graph in 257 vertex pairs.

## Preprint (arXiv Format)

- LaTeX source: [`paper/main.tex`](paper/main.tex)
- Compiled PDF: [`paper/main.pdf`](paper/main.pdf)
- arXiv upload bundle: [`paper/arxiv_submission.tar.gz`](paper/arxiv_submission.tar.gz) (`main.tex` plus the witness as an ancillary file)

## License

Code, documentation, and witness data are released under the [MIT License](LICENSE).
