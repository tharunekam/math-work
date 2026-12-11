import lemmas.SunProductNormA62e

/-!
# A product norm certifies each row with a small shared factor

Session sess-20261211-2258-08fc. These consequences use a62e's local
`charge` theorem, the 91c7b2/062e obstruction argument, and a639's exact
single-residual boundary. The correcting multiplier remains an explicit
hypothesis. No uniform multiplier is constructed here.
-/

namespace SunRowNorm08fc

open SunPrimitiveObstructions (Norm)
open SunSharpResidualA639 (Screened)

/-- A local shared-factor budget suffices to certify this particular row. -/
theorem norm_of_small_shared_factor {h r T : ℕ} (hh : 0 < h) (ht : 0 < T)
    (screen : Screened r) (total : Norm (h * (r * T)))
    (small : h * Nat.gcd r T < 86434013) : Norm r := by
  by_contra bad
  obtain ⟨e, eh, _, _, cost⟩ := SunProductNormA62e.charge hh ht screen bad total
  exact (Nat.not_le_of_gt small)
    (cost.trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd hh eh)))

/-- With no correcting factor, every row below the shared-factor threshold
is itself a norm, regardless of the size of the other factor. -/
theorem norm_of_product_norm {r T : ℕ} (ht : 0 < T) (screen : Screened r)
    (total : Norm (r * T)) (small : Nat.gcd r T < 86434013) : Norm r := by
  apply norm_of_small_shared_factor (h := 1) (by decide) ht screen
  · simpa only [one_mul] using total
  · simpa only [one_mul] using small

private theorem positive_product (S : Finset ℕ) :
    (∀ s ∈ S, 0 < s) → 0 < ∏ s ∈ S, s := by
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp
  · intro r A fresh ih positive
    rw [Finset.prod_insert fresh]
    exact Nat.mul_pos (positive r (Finset.mem_insert_self r A))
      (ih (fun s hs => positive s (Finset.mem_insert_of_mem hs)))

/-- Apply the local criterion to a specified member of a finite product.
The other factors need only be positive; their screens are not required. -/
theorem member_norm_of_small_shared_factor (S : Finset ℕ) {h r : ℕ}
    (hr : r ∈ S) (hh : 0 < h) (screen : Screened r)
    (positive : ∀ s ∈ S.erase r, 0 < s) (total : Norm (h * ∏ s ∈ S, s))
    (small : h * Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013) : Norm r := by
  apply norm_of_small_shared_factor hh (positive_product _ positive) screen
  · rw [Finset.mul_prod_erase S (fun s => s) hr]
    exact total
  · exact small

/-- One certificate for the entire product certifies every screened row
whose individual shared-factor cost is below the boundary. -/
theorem all_norm_of_small_shared_factors (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (screens : ∀ r ∈ S, Screened r) (total : Norm (h * ∏ r ∈ S, r))
    (small : ∀ r ∈ S, h * Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013) :
    ∀ r ∈ S, Norm r := by
  intro r hr
  exact member_norm_of_small_shared_factor S hr hh (screens r hr)
    (fun s hs => (screens s (Finset.mem_of_mem_erase hs)).1) total (small r hr)

end SunRowNorm08fc
