import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import GuardedBundles

/-! Two initial configurations for the bounded two-defect graph problem. -/

namespace W402.DegreeStar

open SimpleGraph W402.GrowthProgram
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a b : V} {minimal : Bool}

/-- Two degree-two marks and cubic ordinary vertices force an even order. -/
theorem subcubic_order (world : World G a b minimal) (distinct : a ≠ b)
    (upper : ∀ v, G.degree v ≤ 3) : Even (Fintype.card V) ∧ Fintype.card V ≤ 20 := by
  classical
  have correct (v : V) :
      G.degree v + (if v = a then 1 else 0) + (if v = b then 1 else 0) = 3 := by
    by_cases atFirst : v = a
    · subst v
      simp only [if_pos rfl, if_neg distinct, Nat.add_zero]
      have lower := world.floor a
      have bound := world.atA
      omega
    · by_cases atSecond : v = b
      · subst v
        simp only [if_neg atFirst, if_pos rfl, Nat.add_zero]
        have lower := world.floor b
        have bound := world.atB
        omega
      · simp only [if_neg atFirst, if_neg atSecond, Nat.add_zero]
        have low := world.ordinary v atFirst atSecond
        exact Nat.le_antisymm (upper v) low
  have total : (∑ v : V, G.degree v) + 1 + 1 = Fintype.card V * 3 := by
    calc
      _ = ∑ v : V, (G.degree v + (if v = a then 1 else 0) +
          (if v = b then 1 else 0)) := by simp [Finset.sum_add_distrib]
      _ = ∑ _v : V, (3 : Nat) := Finset.sum_congr rfl (fun v _ => correct v)
      _ = _ := by simp
  rw [G.sum_degrees_eq_twice_card_edges] at total
  have bound := world.cap
  constructor
  · exact ⟨Fintype.card V / 2, by omega⟩
  · omega

/-- In the other case one may start with the two marks, a new high vertex,
and four distinct new neighbors of degree three. -/
theorem subcubic_or_four_neighbors (world : World G a b true) (distinct : a ≠ b) :
    (Fintype.card V ≤ 20 ∧ ∀ v, G.degree v ≤ 3) ∨
      ∃ (center : V) (leaves : Finset V), center ≠ a ∧ center ≠ b ∧
        4 ≤ G.degree center ∧ leaves.card = 4 ∧
        ∀ leaf ∈ leaves, leaf ≠ a ∧ leaf ≠ b ∧ G.Adj center leaf ∧ G.degree leaf = 3 := by
  classical
  by_cases upper : ∀ v, G.degree v ≤ 3
  · exact Or.inl ⟨(subcubic_order world distinct upper).2, upper⟩
  push_neg at upper
  obtain ⟨center, high⟩ := upper
  have first : center ≠ a := by
    intro same
    subst center
    have bound := world.atA
    omega
  have second : center ≠ b := by
    intro same
    subst center
    have bound := world.atB
    omega
  have enough : 4 ≤ (G.neighborFinset center).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact high
  obtain ⟨leaves, contained, four⟩ := Finset.exists_subset_card_eq enough
  refine Or.inr ⟨center, leaves, first, second, high, four, ?_⟩
  intro leaf member
  have adj : G.Adj center leaf := (G.mem_neighborFinset _ _).mp (contained member)
  have notFirst : leaf ≠ a := by
    intro same
    subst leaf
    exact (Nat.not_lt_of_ge (world.near center (Or.inl adj.symm))) high
  have notSecond : leaf ≠ b := by
    intro same
    subst leaf
    exact (Nat.not_lt_of_ge (world.near center (Or.inr adj.symm))) high
  have low := world.ordinary leaf notFirst notSecond
  have small : G.degree leaf ≤ 3 := by
    by_contra large
    exact world.independent rfl center leaf high (by omega) adj
  exact ⟨notFirst, notSecond, adj, Nat.le_antisymm small low⟩

end W402.DegreeStar

#print axioms W402.DegreeStar.subcubic_order
#print axioms W402.DegreeStar.subcubic_or_four_neighbors
