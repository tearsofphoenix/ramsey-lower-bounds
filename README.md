# Classical Ramsey Number Lower Bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25075903.svg)](https://doi.org/10.5281/zenodo.25075903)

Verified witness graphs, independent exact & structural verifiers, search code, and arXiv preprint establishing **five** new or independently certified classical two-color Ramsey lower bounds (December 2026).

## Certified Records

| Ramsey Bound | Prior Best Known (Dec 11, 2026) | Gain | Witness (`n`) | Method | SHA-256 (`.g6`) | Certificate |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **`R(4, 17) >= 201`** | `200` (Liang–Wu–Xu–Su, as listed in DS1.18; public 199-vertex witness in Allen's repo) | **+1** | [`R4_17_n200.g6`](witnesses/R4_17_n200.g6) (`n = 200`) | Reverse Thin-and-Heal | `b8bda38b7143...1c514291b` | [`R4_17_n200_CERT.md`](certificates/R4_17_n200_CERT.md) |
| **`R(4, 21) >= 267`** | `265` (Allen, Dec 3, 2026) | **+2** | [`R4_21_n266.g6`](witnesses/R4_21_n266.g6) (`n = 266`) | Lazy Saturate-and-Extend | `6897e4b63f23...08dc945e7a0` | [`R4_21_n266_CERT.md`](certificates/R4_21_n266_CERT.md) |
| **`R(10, 22) >= 2493`** | `2489` (Allen, Dec 6, 2026) | **+4** (corollary) | [`R10_22_n2492.g6`](witnesses/R10_22_n2492.g6) (`n = 2492`) | `hept4` 7-Cycle Cascade | `52cc7b31e3c5...e7da0e80cda2` | [`R10_22_n2492_CERT.md`](certificates/R10_22_n2492_CERT.md) |
| **`R(10, 21) >= 2469`** | `2465` (XXER Thm. 9 applied to AlphaEvolve's 616-vertex graph) | **+4** (corollary) | [`R21_10_n2468.g6`](witnesses/R21_10_n2468.g6) (`n = 2468`) | `XXER` Thm. 9 Cascade | `12797e4f2533...b27532085f379` | [`R21_10_n2468_CERT.md`](certificates/R21_10_n2468_CERT.md) |
| **`R(10, 12) >= 859`**\* | `859` attested\* (Leaps in Bounds, Dec 8, 2026); `858` (Allen, Dec 6, 2026) | **0** (independent rediscovery)\* | [`R10_12_n858.g6`](witnesses/R10_12_n858.g6) (`n = 858`) | Inverse XSR (`|M|=24`, `H_37`) | `a6569c261872...232a55b19b8f3a` | [`R10_12_n858_CERT.md`](certificates/R10_12_n858_CERT.md) |

\* For `R(10, 12) >= 859`: `AlexxRussell` submitted an *attested* (externally checked, not yet auto-verified on-site) entry `ramsey-10-12-lower-859` on `leapsinbounds.org` on December 8, 2026. Our `R10_12_n858.g6` is an independently discovered, publicly archived `.g6` witness (with 3 distinct 37-vertex `(10, 3)` component extensions found in 24–65s) independently verified end-to-end by both our verifier suite and `jamesal1/ramsey_records/checkers/check_glue.py`.

Full SHA-256 checksums for all witnesses (`.g6`, `.adj.txt`, `.edges.txt`, `.spec.json`) and component graphs are recorded in [`witnesses/SHA256SUMS`](witnesses/SHA256SUMS).

## One-Command Independent Verification (~25 Seconds)

```bash
make verify
```

This compiles both standalone C exact clique verifiers—**BBMC sequential-coloring branch-and-bound** ([`verifiers/verify_bbmc.c`](verifiers/verify_bbmc.c)) and **Östergård's (2002) bottom-up DP max-clique algorithm** ([`verifiers/verify_ostergard.c`](verifiers/verify_ostergard.c), zero graph coloring)—and runs [`verifiers/verify.py`](verifiers/verify.py), which checks:

1. **SHA-256 integrity** of all 17 archived witness, spec, and component files against [`witnesses/SHA256SUMS`](witnesses/SHA256SUMS);
2. **`R(4, 17) >= 201` (`n = 200`)**: Cross-format bit-for-bit identity (`.g6`, `.adj.txt`, `.edges.txt`), pure-Python `K_4` check, tightness witnesses (`ω = 3, α = 16`), and full zero-symmetry exact verification by both `verify_bbmc` (`1.8s`) and `verify_ostergard` (`9.7s`);
3. **`R(4, 21) >= 267` (`n = 266`)**: Cross-format identity, pure-Python `K_4` check, tightness witnesses (`ω = 3, α = 20`), and exact verification via `verify_bbmc --base-prefix 252 19` (`12.5s`, runtime-verifying the 252-vertex circulant base and its Klein-four multiplicative stabilizer edge-for-edge before checking all 107 active added-vertex subsets);
4. **`R(10, 12) >= 859` (`n = 858`)**: Exact XSR one-part reconstruction from `Paley(797)` and `H_R10_3_n37.g6` over the verified `K_9`-free 24-vertex common subgraph `M` (`ω(M) = 8`), plus independent verification of `H_R10_3_n37.g6` by both `verify_bbmc 10 3` and `verify_ostergard 10 3`;
5. **`R(10, 22) >= 2493` (`n = 2492`) & `R(10, 21) >= 2469` (`n = 2468`)**: Exact chained gluing verification via [`verifiers/verify_glue.py`](verifiers/verify_glue.py) covering the upstream `K9_K11_n617.g6` XSR certificate (`R9_9_n564_AE_core.g6` + `R9_3_n35_AE_c.g6`, `verify_bbmc`/`verify_ostergard` on `R9_3_n35_AE_c.g6`), the verified 8-clique `C` for `hept4(K9_K11_n617, C)`, and `XXER(complement(K9_K11_n617))`.

Every record was additionally cross-checked against independent third-party checkers from `jamesal1/ramsey_records` (`check.c`, `check_kj.py`, `check_glue.py`); see each individual certificate in [`certificates/`](certificates/). `R(4, 17) >= 201` was also checked with the Cliquer library (through `python-igraph`, giving `α = 16`).

## Lean 4 Formal Proof of `R(4, 17) >= 201`

[`lean/`](lean/) contains a self-contained Lean 4 proof (no Mathlib) of

```lean
theorem RamseyLean.R4_17_n200.ramsey_lower : ∃ A : Fin 200 → Fin 200 → Bool, RamseyWitness 200 4 17 A
```

The soundness of the clique checker is proved in Lean. The runs of the checker on the witness use `native_decide`, so they also trust the Lean compiler. See [`lean/README.md`](lean/README.md) for the trusted base.

The library is generic: `python3 lean/gen_cert.py <graph.g6> <s> <t>` generates a certificate for any witness graph.

```bash
make lean   # about 4 minutes
```

## Methods & Source Code

- **Reverse Thin-and-Heal (`src/thin.c`, `src/tabu_ram4.c`)**: Deletes 11 vertices from the 211-vertex `(4, 18)`-witness `K4_K18_n211.g6` to maximize blue `K_17` coverage (568 blue `K_17` left; red degrees `39..55`, 198 of 200 vertices in `48..55`), then heals the remaining 568 conflicts to `0` using exact-obstruction BBMC 2/3-flip tabu search (`R(4, 17) >= 201`).
- **Lazy Hitting-Set Saturate-and-Extend (`src/lazy_extend.c`)**: Exploiting the circulant base prefix `G[0..251]` (`α <= 18`), maintains a candidate triangle-free neighborhood `S` for a new vertex `w` and lazily discovers violating blue `K_20` witnesses in `V \ S` via BBMC, killing each by either growing `S` or adding a `K_4`-safe base-to-added edge (`R(4, 21) >= 267`, `+2` over `n = 264`).
- **Inverse XSR Gluing via Bitset Simulated Annealing (`src/find_M2.c`, `src/extend_H_sa.c`)**: First extracts a high-density, blue-triangle-free, `K_{k-1}`-free 24-vertex induced subgraph `M` inside `Paley(797)`, then fixes `M` on `0..23` and optimizes a 37-vertex `(10, 3)`-graph `H` around `M` via 64-bit bitset SA (`R(10, 12) >= 859`, 3 distinct solutions found in 24–65s).
- **Gluing Cascades (`verifiers/verify_glue.py`)**: Propagates the Dec 7, 2026 `(9, 11)`-graph `K9_K11_n617.g6` through both the Lean-verified `hept4` 7-cycle construction (`R(10, 22) >= 2493`) and XXER Theorem 9 (`R(10, 21) >= 2469`).
- **Full Research Codebase ([`src/research/`](src/research/))**: Archives all 38 additional C/Python solvers (Cayley/`Z_2`/`Z_3` CEGAR, LNS SAT/MILP, tabu v1–v3, hitting-set, XSR embedding, joint `(M, H)` co-annealing, and `ramsey-kit`); see [`src/research/README.md`](src/research/README.md).

## Citation

Please cite the Zenodo archive [doi:10.5281/zenodo.25075903](https://doi.org/10.5281/zenodo.25075903). GitHub's "Cite this repository" button uses [`CITATION.cff`](CITATION.cff).

## Preprint (arXiv Format)

- LaTeX source: [`paper/main.tex`](paper/main.tex)
- Compiled PDF: [`paper/main.pdf`](paper/main.pdf)
- arXiv upload bundle: [`paper/arxiv_submission.tar.gz`](paper/arxiv_submission.tar.gz)

## License

Code, documentation, and witness data are released under the [MIT License](LICENSE).
