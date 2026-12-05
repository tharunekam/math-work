import Mathlib

/-! Abstract gain bounds for independent exchange components.
The combinatorial square-free exchange construction is a separate written argument. -/
namespace MathFleet.W58.ExchangeComponents

theorem positive_gain_budget {ι : Type*} (s : Finset ι)
    (g : ι → ℤ) (d : ℤ)
    (h : ∀ t : Finset ι, t ⊆ s → t.sum g ≤ d) :
    (s.filter (fun i => 0 < g i)).sum g ≤ d := by
  exact h _ (Finset.filter_subset _ _)

theorem balanced_components {ι : Type*} (s : Finset ι)
    (g : ι → ℤ)
    (hp : ∀ t : Finset ι, t ⊆ s → t.sum g ≤ 0)
    (hm : ∀ t : Finset ι, t ⊆ s → t.sum (fun i => -g i) ≤ 0)
    (i : ι) (hi : i ∈ s) : g i = 0 := by
  have hsub : ({i} : Finset ι) ⊆ s := Finset.singleton_subset_iff.mpr hi
  have h1 := hp {i} hsub
  have h2 := hm {i} hsub
  simp only [Finset.sum_singleton] at h1 h2
  omega

theorem variant_balance {ι : Type*} (s t : Finset ι)
    (g : ι → ℤ) (ht : t ⊆ s)
    (hp : ∀ u : Finset ι, u ⊆ s → u.sum g ≤ 0)
    (hm : ∀ u : Finset ι, u ⊆ s → u.sum (fun i => -g i) ≤ 0) :
    t.sum g = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact balanced_components s g hp hm i (ht hi)

end MathFleet.W58.ExchangeComponents

#print axioms MathFleet.W58.ExchangeComponents.positive_gain_budget
#print axioms MathFleet.W58.ExchangeComponents.balanced_components
#print axioms MathFleet.W58.ExchangeComponents.variant_balance
