import lemmas.WeightedSidonCollisionC022

/-!
# A finite close-scale loss bound for weighted low pairs

Session `sess-20261210-0111-c022`.  This is the finite pair-sum step behind
the separation in polarized-9c42's section 3, building on W96, session3727,
and e7c4.  The forward-neighborhood hypothesis is explicit; no asymptotic
estimate for it or conclusion about the open bounded-means problem is assumed.
-/

namespace CloseScaleBudgetC022

open Finset WeightedSidonCollisionC022

/-- In any selected family of increasing low pairs, the mass removed by
requiring `A * a < c` is at most the total low weight times a uniform bound
on the weight of the forward neighborhood `a < c ≤ A * a`. -/
theorem close_scale_budget (P : Finset ℕ) (w : ℕ → ℕ) (A D : ℕ) (S : Finset Pair)
    (hS : S ⊆ incPairs P)
    (hD : ∀ a ∈ P, (∑ c ∈ P with a < c ∧ c ≤ A*a, w c) ≤ D) :
    (∑ p ∈ S, pairWeight w p) ≤
      (∑ a ∈ P, w a)*D + ∑ p ∈ S with A*p.1 < p.2, pairWeight w p := by
  have hclose :
      (∑ p ∈ S with p.2 ≤ A*p.1, pairWeight w p) ≤ (∑ a ∈ P, w a)*D := by
    calc
      _ ≤ ∑ p ∈ P ×ˢ P with p.1 < p.2 ∧ p.2 ≤ A*p.1, pairWeight w p := by
        apply sum_le_sum_of_subset
        intro p hp
        obtain ⟨hpS, hnear⟩ := mem_filter.mp hp
        obtain ⟨hprod, hlt⟩ := mem_filter.mp (hS hpS)
        exact mem_filter.mpr ⟨hprod, hlt, hnear⟩
      _ = ∑ a ∈ P, w a * (∑ c ∈ P with a < c ∧ c ≤ A*a, w c) := by
        simp only [sum_filter, sum_product, mul_sum, pairWeight, mul_ite, mul_zero]
      _ ≤ ∑ a ∈ P, w a * D :=
        sum_le_sum fun a ha => Nat.mul_le_mul_left (w a) (hD a ha)
      _ = _ := (sum_mul ..).symm
  calc
    _ = (∑ p ∈ S with p.2 ≤ A*p.1, pairWeight w p) +
        ∑ p ∈ S with A*p.1 < p.2, pairWeight w p := by
      simpa only [not_le] using
        (sum_filter_add_sum_filter_not S (fun p => p.2 ≤ A*p.1) (pairWeight w)).symm
    _ ≤ _ := Nat.add_le_add_right hclose _

end CloseScaleBudgetC022

#print axioms CloseScaleBudgetC022.close_scale_budget
