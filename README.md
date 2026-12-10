# Classical Ramsey Number Lower Bounds

Verified witness graphs, independent zero-symmetry verifiers, search code, and arXiv preprint establishing new classical two-color Ramsey lower bounds.

## Records

| Ramsey Bound | Prior Best Known | Witness (`n`) | Formats | SHA-256 (`.g6`) | Certificate |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **`R(4, 17) >= 201`** | `200` (`[LiaWXS]`, 2011, unpublished; `182` published `[LuSS1]`) | `n = 200` | [`.g6`](witnesses/R4_17_n200.g6) · [`.adj.txt`](witnesses/R4_17_n200.adj.txt) · [`.edges.txt`](witnesses/R4_17_n200.edges.txt) | `b8bda38b7143cd989c4c4927b67257da8436fc93bdeb821cfd187cd1c514291b` | [`R4_17_n200_CERT.md`](certificates/R4_17_n200_CERT.md) |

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

The witness was additionally verified with two more independent checkers (`ramsey-kit` and `jamesal1/ramsey_records/checkers/check.c`); see [`certificates/R4_17_n200_CERT.md`](certificates/R4_17_n200_CERT.md).

## Method Summary ("Reverse Thin-and-Heal")

1. **Reverse Vertex Thinning (`src/thin.c`)**: Starting from the 211-vertex `K_4`-free `R(4, 18) >= 212` witness `K4_K18_n211.g6` (J. Allen, `jamesal1/ramsey_records`, Dec 2026), we greedily delete 11 vertices maximizing coverage of blue `K_17` cliques down to `n = 200`. This produces a balanced, nearly regular initial graph (`red_K4 = 0`, `blue_K17 = 568`, red degrees `48..55`) avoiding the hollowed-out low-degree seam artifacts typical of `+1` vertex extension.
2. **Exact-Obstruction BBMC Tabu Search (`src/tabu_ram4.c`)**: Combining incremental BBMC exact clique counting with exact blocking-clique 2/3-flip moves (`try_exact_obstruction`), low-degree neutral rebalancing, and mild-rewind rewiring, conflicts descend cleanly `568 -> 24 -> 10 -> 1 -> 0` on an Apple M4 Pro.

## Preprint (arXiv Format)

- LaTeX source: [`paper/main.tex`](paper/main.tex)
- Compiled PDF: [`paper/main.pdf`](paper/main.pdf)
- arXiv upload bundle: [`paper/arxiv_submission.tar.gz`](paper/arxiv_submission.tar.gz)

## License

Code, documentation, and witness data are released under the [MIT License](LICENSE).
