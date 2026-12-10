import Ramsey417.Data
import Ramsey417.Checker

/-! The witness graph, its complement, and the full vertex set, as bitmasks. -/

namespace Ramsey417

/-- Number of vertices. -/
abbrev n : Nat := 200

/-- The full vertex set `{0, …, 199}`. -/
def allVerts : Nat := 2 ^ n - 1

/-- Adjacency masks of the complement graph (no loops). -/
def compMasks : Array Nat :=
  (List.range n).toArray.map fun i => minus (minus allVerts (witnessMasks.getD i 0)) (bit i)

/-- The red graph `G₂₀₀` as a Boolean adjacency function. -/
def A (i j : Fin n) : Bool := adj witnessMasks i.val j.val

end Ramsey417
