/-!
# A verified bitset branch-and-bound clique checker

Graphs are given as an `Array Nat` of adjacency bitmasks; vertex sets are `Nat` bitmasks.
`search M fuel P k = true` certifies that the graph `M` has no clique of size `k`
inside the vertex set `P` (`search_sound`).

The search is the classical greedy-colouring branch and bound (Tomita / San Segundo):
at every node the candidate set is partitioned greedily into independent sets
("colour classes"); a clique meets each class in at most one vertex, so fewer than `k`
classes prunes the node. Otherwise we branch on one vertex `v`: cliques through `v` lie
in `N(v)`, the others avoid `v`.

The soundness proof does not depend on the greedy choices being good, on any fuel
being large enough, or on the input graph being symmetric: exhausted fuel only makes
the checker answer `false` ("no certificate"), never a wrong `true`.
-/

namespace RamseyLean

/-! ## Bitmask primitives -/

/-- Adjacency in the graph given by the bitmasks `M`. -/
def adj (M : Array Nat) (a b : Nat) : Bool := (M.getD a 0).testBit b

/-- `a \ b` on bitmasks. -/
def minus (a b : Nat) : Nat := a &&& (a ^^^ b)

/-- The singleton set `{v}`. -/
def bit (v : Nat) : Nat := 1 <<< v

theorem testBit_minus (a b i : Nat) :
    (minus a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold minus
  rw [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem testBit_bit (v i : Nat) : (bit v).testBit i = decide (v = i) := by
  unfold bit
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- The highest set bit of a nonzero mask is set. -/
theorem testBit_log2 {P : Nat} (h : P ≠ 0) : P.testBit P.log2 = true := by
  apply Classical.byContradiction
  intro hb
  have hb' : P.testBit P.log2 = false := by simpa using hb
  have hlt : P < 2 ^ P.log2 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hgt | heq
    · apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hgt)
    · subst heq; exact hb'
  exact absurd (Nat.log2_self_le h) (Nat.not_le.mpr hlt)

/-! ## Cliques -/

/-- Symmetric adjacency: both directions present. -/
def SAdj (M : Array Nat) (a b : Nat) : Prop := adj M a b = true ∧ adj M b a = true

/-- The relation a clique list satisfies pairwise. -/
def CRel (M : Array Nat) (a b : Nat) : Prop := a ≠ b ∧ SAdj M a b

/-- `S` is a clique of `M` (as a list of distinct vertices). -/
def IsClique (M : Array Nat) (S : List Nat) : Prop := S.Pairwise (CRel M)

/-- All elements of `S` lie in the vertex set `P`. -/
def InSet (P : Nat) (S : List Nat) : Prop := ∀ x ∈ S, P.testBit x = true

theorem CRel.symm {M : Array Nat} {a b : Nat} (h : CRel M a b) : CRel M b a :=
  ⟨fun e => h.1 e.symm, h.2.2, h.2.1⟩

theorem pairwise_forall {R : Nat → Nat → Prop} (hs : ∀ {a b}, R a b → R b a) :
    ∀ {l : List Nat}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact h.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hs (h.1 a ha')
      · exact pairwise_forall hs h.2 ha' hb' hne

theorem length_split (p : Nat → Bool) :
    ∀ l : List Nat, l.length = (l.filter p).length + (l.filter (fun x => !p x)).length
  | [] => rfl
  | x :: l => by
    have ih := length_split p l
    cases hx : p x <;> simp [hx, ih] <;> omega

/-- A list that is pairwise `R`-related but has no two `R`-related members has length ≤ 1. -/
theorem length_le_one_of_pairwise {R : Nat → Nat → Prop} {l : List Nat}
    (h : l.Pairwise R) (hno : ∀ a ∈ l, ∀ b ∈ l, ¬ R a b) : l.length ≤ 1 := by
  match l, h with
  | [], _ => exact Nat.zero_le _
  | [_], _ => exact Nat.le_refl _
  | a :: b :: _, h =>
    rw [List.pairwise_cons] at h
    exact absurd (h.1 b (by simp)) (hno a (by simp) b (by simp))

/-! ## Greedy colour classes -/

/-- Not adjacent in at least one direction. -/
def NA (M : Array Nat) (a b : Nat) : Prop := adj M a b = false ∨ adj M b a = false

theorem NA.symm {M : Array Nat} {a b : Nat} (h : NA M a b) : NA M b a := Or.symm h

theorem not_CRel_of_NA {M : Array Nat} {a b : Nat} (h : NA M a b) : ¬ CRel M a b := by
  intro hc
  rcases h with h | h
  · rw [hc.2.1] at h; cases h
  · rw [hc.2.2] at h; cases h

/-- Greedily grow an independent set `cls` from the candidates `cur`:
take the highest candidate `v`, then drop `v` and its out-neighbours from `cur`. -/
def buildClass (M : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, cls => cls
  | f + 1, cur, cls =>
    if cur = 0 then cls
    else
      let v := cur.log2
      buildClass M f (minus (minus cur (bit v)) (M.getD v 0)) (cls ||| bit v)

/-- `cls` is independent (every pair non-adjacent in some direction). -/
def Indep (M : Array Nat) (cls : Nat) : Prop :=
  ∀ a b, cls.testBit a = true → cls.testBit b = true → a ≠ b → NA M a b

/-- No member of `cls` is a candidate, and members of `cls` are non-adjacent to candidates. -/
def Cross (M : Array Nat) (cls cur : Nat) : Prop :=
  ∀ a b, cls.testBit a = true → cur.testBit b = true → a ≠ b ∧ NA M a b

theorem buildClass_indep (M : Array Nat) :
    ∀ (f cur cls : Nat), Indep M cls → Cross M cls cur → Indep M (buildClass M f cur cls)
  | 0, _, _, hI, _ => hI
  | f + 1, cur, cls, hI, hC => by
    unfold buildClass
    split
    · exact hI
    · rename_i hcur
      apply buildClass_indep M f
      · -- the new class `cls ∪ {v}` is independent
        intro a b ha hb hab
        simp only [Nat.testBit_or, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at ha hb
        have hv := testBit_log2 hcur
        rcases ha with ha | rfl <;> rcases hb with hb | rfl
        · exact hI a b ha hb hab
        · exact (hC a _ ha hv).2
        · exact ((hC b _ hb hv).2).symm
        · exact absurd rfl hab
      · -- the new candidate set avoids the class and is non-adjacent to it
        intro a b ha hb
        simp only [testBit_minus, testBit_bit, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hb
        obtain ⟨⟨hbcur, hbv⟩, hbN⟩ := hb
        simp only [Nat.testBit_or, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at ha
        rcases ha with ha | rfl
        · exact hC a b ha hbcur
        · exact ⟨hbv, Or.inl hbN⟩

/-! ## Colouring bound -/

/-- Greedy colouring of `rem`: `some (number of classes, last class)` if it finishes
within the fuel. -/
def cover (M : Array Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | f + 1, rem =>
    if rem = 0 then some (0, 0)
    else
      let cls := buildClass M 512 rem 0
      match cover M f (minus rem cls) with
      | none => none
      | some (m, last) => some (m + 1, if m = 0 then cls else last)

theorem cover_bound (M : Array Nat) :
    ∀ (f rem m last : Nat) (S : List Nat), cover M f rem = some (m, last) →
      IsClique M S → InSet rem S → S.length ≤ m
  | 0, _, _, _, _, h, _, _ => by simp [cover] at h
  | f + 1, rem, m, last, S, h, hS, hin => by
    unfold cover at h
    split at h
    · -- empty candidate set: the clique is empty
      rename_i h0
      cases S with
      | nil => exact Nat.zero_le _
      | cons x _ =>
        have := hin x (by simp)
        rw [h0, Nat.zero_testBit] at this
        cases this
    · rename_i hne
      dsimp only at h
      generalize hcls : buildClass M 512 rem 0 = cls at h
      have hI : Indep M cls := by
        rw [← hcls]
        apply buildClass_indep
        · intro a b ha; simp at ha
        · intro a b ha; simp at ha
      split at h
      · cases h
      · rename_i m' last' hrec
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        rw [length_split (fun x => cls.testBit x) S]
        -- the clique meets the class at most once
        have h1 : (S.filter (fun x => cls.testBit x)).length ≤ 1 := by
          apply length_le_one_of_pairwise (hS.filter _)
          intro a ha b hb hab
          rw [List.mem_filter] at ha hb
          exact not_CRel_of_NA (hI a b ha.2 hb.2 hab.1) hab
        -- the rest of the clique lies in `rem \ cls`
        have h2 : (S.filter (fun x => !cls.testBit x)).length ≤ m' := by
          apply cover_bound M f (minus rem cls) m' last' _ hrec (hS.filter _)
          intro x hx
          rw [List.mem_filter] at hx
          rw [testBit_minus, hin x hx.1, hx.2]
          rfl
        omega

/-! ## Branch and bound -/

/-- `search M fuel P k = true` certifies: no `k`-clique of `M` inside `P`. -/
def search (M : Array Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, P, k =>
    if k = 0 then false
    else
      let c := cover M 512 P
      match c with
      | some (m, last) =>
        if m < k then true
        else
          let v := if last = 0 then P.log2 else last.log2
          search M f (minus P (bit v) &&& M.getD v 0) (k - 1) && search M f (minus P (bit v)) k
      | none =>
        let v := P.log2
        search M f (minus P (bit v) &&& M.getD v 0) (k - 1) && search M f (minus P (bit v)) k

/-- Splitting on any vertex `v` is sound, wherever `v` came from. -/
theorem branch_sound (M : Array Nat) (P k v : Nat)
    (hin : ∀ S, IsClique M S → InSet (minus P (bit v) &&& M.getD v 0) S → S.length < k - 1)
    (hout : ∀ S, IsClique M S → InSet (minus P (bit v)) S → S.length < k) :
    ∀ S, IsClique M S → InSet P S → S.length < k := by
  intro S hS hP
  rw [length_split (fun x => decide (x = v)) S]
  have hrest : InSet (minus P (bit v))
      (S.filter (fun x => !decide (x = v))) := by
    intro x hx
    rw [List.mem_filter] at hx
    have hxv : x ≠ v := by have := hx.2; simp at this; exact this
    rw [testBit_minus, hP x hx.1, testBit_bit]
    simp [Ne.symm hxv]
  by_cases hvS : v ∈ S
  · -- cliques through `v`: the other members are neighbours of `v`
    have h1 : (S.filter (fun x => decide (x = v))).length ≤ 1 := by
      apply length_le_one_of_pairwise (hS.filter _)
      intro a ha b hb hab
      rw [List.mem_filter] at ha hb
      have : a = b := by simp at ha hb; rw [ha.2, hb.2]
      exact hab.1 this
    have h2 := hin (S.filter (fun x => !decide (x = v))) (hS.filter _) (by
      intro x hx
      have hx' := hx
      rw [List.mem_filter] at hx'
      have hxv : x ≠ v := by have := hx'.2; simp at this; exact this
      have hc := pairwise_forall (fun h => CRel.symm h) hS hvS hx'.1 (Ne.symm hxv)
      rw [Nat.testBit_and, hrest x hx]
      exact hc.2.1)
    omega
  · have h0 : (S.filter (fun x => decide (x = v))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; simp; intro h; subst h; exact hvS hx
    have h2 := hout (S.filter (fun x => !decide (x = v))) (hS.filter _) hrest
    omega

theorem search_sound (M : Array Nat) :
    ∀ (f P k : Nat), search M f P k = true →
      ∀ S, IsClique M S → InSet P S → S.length < k
  | 0, _, _, h => by simp [search] at h
  | f + 1, P, k, h => by
    unfold search at h
    split at h
    · cases h
    · rename_i hk
      dsimp only at h
      split at h
      · rename_i m last hc
        split at h
        · rename_i hmk
          intro S hS hP
          exact Nat.lt_of_le_of_lt (cover_bound M 512 P m last S hc hS hP) hmk
        · rw [Bool.and_eq_true] at h
          exact branch_sound M P k _ (search_sound M f _ _ h.1) (search_sound M f _ _ h.2)
      · rw [Bool.and_eq_true] at h
        exact branch_sound M P k _ (search_sound M f _ _ h.1) (search_sound M f _ _ h.2)

end RamseyLean
