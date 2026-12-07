import H4FinalNative

/-! An integer certificate for a rank-one quadratic inequality on the representation counts. -/

open Finset AdditiveCombinatorics

namespace Erdos28.FinsetCollision

/-- A pointwise domination of twice a rank-one Gram matrix bounds the weighted
sum and difference histograms after completing a square about any integer Y. -/
theorem spectral_cut (T : Finset ℕ) (N : ℕ) (bound : ∀ i ∈ T, i ≤ N)
    (C V A : ℕ → ℤ) (Y δ : ℤ)
    (pairs : ∀ i ∈ T, ∀ j ∈ T, 2 * A i * A j ≤
      C (i+j) + V ((i:ℤ)-(j:ℤ)).natAbs + δ) :
    -(∑ s ∈ Finset.Iic (2*N), C s * (sumRep (T : Set ℕ) s : ℤ)) -
      2 * (∑ h ∈ Finset.Icc 1 N, V h * (differenceRep T (h:ℤ) : ℤ)) +
      4 * Y * (∑ i ∈ T, A i) ≤
      V 0 * (T.card : ℤ) + 2 * Y^2 + δ * (T.card : ℤ)^2 := by
  classical
  have square : (∑ p ∈ T ×ˢ T, A p.1 * A p.2) = (∑ i ∈ T, A i)^2 := by
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have const : (∑ _p ∈ T ×ˢ T, δ) = (T.card : ℤ)^2 * δ := by
    simp [Finset.card_product, sq, mul_assoc]
  have allPairs :
      (∑ p ∈ T ×ˢ T, 2 * (A p.1 * A p.2)) ≤
      ∑ p ∈ T ×ˢ T, (C (p.1+p.2) + V ((p.1:ℤ)-(p.2:ℤ)).natAbs + δ) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    simpa only [mul_assoc] using pairs p.1 hi p.2 hj
  rw [← Finset.mul_sum, square] at allPairs
  simp only [Finset.sum_add_distrib, sum_kernel T N bound C,
    difference_kernel T N bound V, const] at allPairs
  nlinarith only [allPairs, sq_nonneg ((∑ i ∈ T, A i) - Y)]

end Erdos28.FinsetCollision

#print axioms Erdos28.FinsetCollision.spectral_cut
