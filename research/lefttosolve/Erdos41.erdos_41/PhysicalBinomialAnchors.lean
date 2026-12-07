module
prelude
public import IntegralAnchorCapacity
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace Erdos41.OrderedIntegralAnchors

theorem ways_eq_choose (n k : ℕ) : ways n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [ways, Nat.choose_succ_succ, ih, ih, Nat.add_comm]

/-- Simultaneous Mathlib binomial capacities for the original site generators. -/
theorem binomial_capacity {G : Type u} [AddGroup G] (sites : List G) :
    ∃ a : List G, a.Sublist sites ∧ (∀ x ∈ sites, Span a x) ∧
      ∀ (k : ℕ) (allowed : List G), level sites k ⊆ allowed → a.length.choose k ≤ allowed.length := by
  obtain ⟨a,sub,spans,bound⟩ := anchors_with_capacity
    (fun _ _ _ h => add_left_cancel h) add_sub_cancel_right sites
  exact ⟨a,sub,spans,fun k allowed h => ways_eq_choose a.length k ▸ bound k allowed h⟩

end Erdos41.OrderedIntegralAnchors
#print axioms Erdos41.OrderedIntegralAnchors.binomial_capacity
