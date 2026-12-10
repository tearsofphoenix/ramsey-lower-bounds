import Ramsey417.Graph

/-!
# `R(4, 17) ≥ 201`

We exhibit a graph on 200 vertices with no clique of size 4 and no independent set of
size 17. The two clique-freeness facts are reduced, via the soundness theorem
`Ramsey417.search_sound`, to two runs of a verified branch-and-bound checker, which are
evaluated with `native_decide` (trusting the Lean compiler, see `README.md`).
-/

namespace Ramsey417

/-- `A` is a two-colouring of the edges of `K_n` (red = `true`) with no red `K_s`
and no blue `K_t`. Here a red (blue) `K_m` is a list of `m` pairwise distinct vertices,
every two of which are joined by a red (blue) edge. -/
def RamseyWitness (n s t : Nat) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
  (∀ S : List (Fin n), S.Pairwise (fun a b => a ≠ b ∧ A a b = true) → S.length < s) ∧
  (∀ S : List (Fin n), S.Pairwise (fun a b => a ≠ b ∧ A a b = false) → S.length < t)

/-! ### Computational facts (checked by `native_decide`) -/

theorem A_symm : ∀ i j : Fin n, A i j = A j i := by native_decide

theorem A_irrefl : ∀ i : Fin n, A i i = false := by native_decide

theorem comp_spec :
    ∀ i j : Fin n, adj compMasks i.val j.val = (decide (i ≠ j) && !A i j) := by native_decide

/-- No red `K₄`: the verified checker succeeds on `G₂₀₀`. -/
theorem search_red : search witnessMasks 1000 allVerts 4 = true := by native_decide

/-- No blue `K₁₇`: the verified checker succeeds on the complement of `G₂₀₀`. -/
theorem search_blue : search compMasks 1000 allVerts 17 = true := by native_decide

/-! ### From the checker to the theorem -/

theorem inSet_all (S : List (Fin n)) : InSet allVerts (S.map Fin.val) := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  unfold allVerts
  rw [Nat.testBit_two_pow_sub_one]
  simp [y.isLt]

theorem no_red_K4 :
    ∀ S : List (Fin n), S.Pairwise (fun a b => a ≠ b ∧ A a b = true) → S.length < 4 := by
  intro S hS
  have hcl : IsClique witnessMasks (S.map Fin.val) := by
    apply hS.map
    intro a b ⟨hab, h⟩
    refine ⟨fun e => hab (Fin.ext e), h, ?_⟩
    have := A_symm a b
    rw [h] at this
    exact this.symm
  have := search_sound witnessMasks 1000 allVerts 4 search_red _ hcl (inSet_all S)
  simpa using this

theorem no_blue_K17 :
    ∀ S : List (Fin n), S.Pairwise (fun a b => a ≠ b ∧ A a b = false) → S.length < 17 := by
  intro S hS
  have hcl : IsClique compMasks (S.map Fin.val) := by
    apply hS.map
    intro a b ⟨hab, h⟩
    have hba : A b a = false := by rw [A_symm]; exact h
    refine ⟨fun e => hab (Fin.ext e), ?_, ?_⟩
    · show adj compMasks a.val b.val = true
      rw [comp_spec, h]; simp [hab]
    · show adj compMasks b.val a.val = true
      rw [comp_spec, hba]; simp [Ne.symm hab]
  have := search_sound compMasks 1000 allVerts 17 search_blue _ hcl (inSet_all S)
  simpa using this

/-- **Main theorem.** There is a 2-colouring of `K₂₀₀` with no red `K₄` and no blue `K₁₇`;
equivalently, `R(4, 17) > 200`, i.e. `R(4, 17) ≥ 201`. -/
theorem ramsey_4_17_ge_201 : ∃ A : Fin 200 → Fin 200 → Bool, RamseyWitness 200 4 17 A :=
  ⟨A, A_symm, A_irrefl, no_red_K4, no_blue_K17⟩

end Ramsey417
