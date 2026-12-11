# Lean 4 certificates for Ramsey lower bounds

A self-contained Lean 4 library (core Lean only, no Mathlib) that turns an explicit
witness graph into a machine-checked proof of a Ramsey lower bound `R(s, t) > n`.

| Certificate | Statement | Build time |
| :--- | :--- | :--- |
| `RamseyLean/Certs/R4_17_n200.lean` | `R(4, 17) ≥ 201` | ≈ 4 min |
| `RamseyLean/Certs/R3_3_n5_C5.lean` | `R(3, 3) ≥ 6` (the 5-cycle; a small example) | < 1 s |

Each certificate proves

```lean
theorem RamseyLean.<Name>.ramsey_lower : ∃ A : Fin n → Fin n → Bool, RamseyWitness n s t A
```

`RamseyWitness n s t A` (in `RamseyLean/Witness.lean`) says that `A` is symmetric and
loopless (a red/blue colouring of the edges of `K_n`), every list of pairwise distinct,
pairwise red-adjacent vertices has length `< s`, and every list of pairwise distinct,
pairwise blue-adjacent vertices has length `< t`. That is exactly `R(s, t) > n`.
Check this definition yourself: it is the only part of the statement you need to trust.

## Build

```bash
cd lean
lake build
```

`lake build` succeeds only if every proof checks. To list the axioms used:

```lean
import RamseyLean
#print axioms RamseyLean.R4_17_n200.ramsey_lower
-- [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
```

## New certificates

```bash
python3 lean/gen_cert.py <graph.g6> <s> <t> [Name]
cd lean && lake build
```

`gen_cert.py` writes `RamseyLean/Certs/<Name>.lean` and adds it to `RamseyLean.lean`.
If the graph is not an `(s, t)`-graph, the build fails: `native_decide` reports that
the claimed fact is false. Running the generator with `t` one too small for the
5-cycle, for example, is rejected.

Build time is about 16 µs per search node of the checker. The C program
`verifiers/verify_recolor.c` runs the same algorithm and prints the node count, so
you can estimate the Lean build time first. For example, `R(4, 21) ≥ 267` takes about
2.6 × 10⁹ nodes, so its certificate would need about half a day to build.

## Structure

| File | Content |
| :--- | :--- |
| `RamseyLean/Checker.lean` | A bitset branch-and-bound clique checker `search` and its soundness proof `search_sound` |
| `RamseyLean/Witness.lean` | The definition `RamseyWitness` and `witness_of_checks`, which turns five checked facts into it |
| `RamseyLean/Certs/*.lean` | Generated certificates: the adjacency bitmasks and the five facts |
| `gen_cert.py` | The certificate generator (Python standard library only) |

## Trusted base

* **Soundness is fully proved in the kernel.** `search_sound` and `witness_of_checks`
  use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. They
  hold for every input graph, every branching choice and every amount of fuel: running
  out of fuel can only make the checker answer `false`, never a wrong `true`.
* **Each certificate has five computational facts checked with `native_decide`**: the
  checker run on the graph (no `K_s`) and on its complement (no `K_t`), plus three
  `n × n` table checks (symmetry, no loops, complement masks). `native_decide`
  evaluates compiled code, so these facts also trust the Lean compiler and runtime
  (the axioms `Lean.ofReduceBool` and `Lean.trustCompiler`). This is the usual trust
  model for large computational proofs in Lean. A fully kernel-checked version would
  have to replay millions of search nodes in the kernel, which is not practical.

The checker is a greedy-colouring branch and bound that recolours at every node and
branches on a vertex of the last colour class. It is a different algorithm and a
different implementation from `verifiers/verify_bbmc.c` and `verifiers/verify_ostergard.c`.
