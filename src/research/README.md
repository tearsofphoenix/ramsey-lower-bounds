# Full Research & Experimental Codebase

This directory archives all additional C and Python solvers, SAT/CEGAR pipelines, hitting-set engines, XSR gluing searchers, and auxiliary verification tools developed during this Ramsey lower-bound campaign. The five core production solvers used to generate the published records live one level up in [`../`](../) and are compiled via `make solvers`.

## Directory Index

### 1. Exact Clique Oracles & Auxiliary Verifiers
- `bbmc_lib.c` — Shared-library bitset BBMC clique oracle used by Python extension/verification scripts (`libbbmc.so`).
- `verify_bk.c` — Standalone Bron–Kerbosch exact clique verifier.
- `ramsey-kit/ram.c`, `ramsey-kit/ram2.c`, `ramsey-kit/canon.py`, `ramsey-kit/extend2.py`, `ramsey-kit/tools.py` — Baseline Ramsey checker and local-repair toolkit.

### 2. Tabu Search & Local Repair Engines (Evolution Leading to `../tabu_ram4.c`)
- `ram3.c` — Early incremental tabu/local-repair engine.
- `tabu_ram.c`, `tabu_ram2.c`, `tabu_ram3.c` — Iterative BBMC-accelerated tabu search prototypes (weighted 1-flips, ejection chains, exact obstruction evaluation, neutral rebalancing).
- `run_scout.py` — Multi-core parallel experiment launcher and scout harness.

### 3. Circulant-Prefix & Hitting-Set Extension (`R(4, 21)` & `R(4, t)` Family)
- `hit_solver.c`, `hit_sa.c`, `hit_sa2.c` — Hitting-set and simulated-annealing vertex extension prototypes.
- `sat_extend.c`, `diag_sat.c`, `lazy_diag.c` — SAT/lazy-constraint vertex and diagonal extension engines.
- `sat_k21.py`, `push_r4_21.py`, `push_r4_21_n266.py`, `attack_k20_k23.py`, `test_k21_onepair.c` — Targeted `R(4, 20)`–`R(4, 23)` circulant-prefix saturation and SAT extension scripts.

### 4. Algebraic / Block-Circulant CEGAR & Surgical Search
- `cayley_cegar.py`, `c_oracle.c` — Cayley-graph CEGAR SAT loop with C bitset clique oracle.
- `z2_cegar.py`, `z2_oracle.c`, `z2block.c` — 2-block circulant (`Z_2`-lift) CEGAR and local search solvers.
- `z3_cegar.py`, `z3_oracle.c` — 3-block circulant (`Z_3`-lift) CEGAR solver.
- `circ_probe.c`, `surg_fast.c`, `surg_z457.c`, `probe_r9_17.c`, `push_r9_17.c` — Circulant & surgical perturbation probes for larger off-diagonal cells.

### 5. Large-Neighborhood Search (LNS) with SAT / MILP
- `lns_sat.py`, `lns_milp.py`, `lns_oracle.c` — Large-neighborhood SAT/MILP repair around low-conflict tabu states.

### 6. XSR Gluing, Common-Subgraph Extraction, and Inverse `H` Extension
- `find_M.c` — Initial common induced subgraph `M` extractor (superseded by `../find_M2.c`).
- `xsr_embed.c` — Direct `H`-into-`G` induced subgraph embedding searcher for XSR gluing.
- `extend_H_tabu.c`, `extend_H_sat.py` — Tabu and PySAT inverse `H`-extenders (complementary to `../extend_H_sa.c`).
- `joint_MH_sa.c` — Joint `(M, H)` co-annealing solver for simultaneous subgraph extraction and `H` synthesis.
