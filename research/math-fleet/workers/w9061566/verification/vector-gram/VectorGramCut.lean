import H4FinalNative

open Finset AdditiveCombinatorics

namespace Erdos28.FinsetCollision

/-- An integer Gram majorant gives an affine cut for every integral center.
The coordinate index is arbitrary, including the five-coordinate witness. -/
theorem vector_gram_cut {ι : Type*} (I : Finset ι) (T : Finset ℕ) (N : ℕ)
    (bounded : ∀ a ∈ T, a ≤ N) (A : ι → ℕ → ℤ) (W L : ℕ → ℤ)
    (c : ι → ℤ) (t δ : ℤ)
    (pairs : ∀ a ∈ T, ∀ b ∈ T, (∑ i ∈ I, A i a * A i b) ≤
      W ((a:ℤ)-(b:ℤ)).natAbs - t - L (a+b) + δ) :
    (∑ s ∈ Finset.Iic (2*N), L s*(sumRep (T : Set ℕ) s:ℤ)) -
      2*(∑ h ∈ Finset.Icc 1 N, W h*(differenceRep T (h:ℤ):ℤ)) +
      2*(∑ i ∈ I, c i*(∑ a ∈ T, A i a)) ≤
      (T.card:ℤ)*W 0 - (t-δ)*(T.card:ℤ)^2 + ∑ i ∈ I, (c i)^2 := by
  classical
  let G (i : ι) := ∑ a ∈ T, A i a
  have prod (i : ι) : (∑ p ∈ T ×ˢ T, A i p.1 * A i p.2) = (G i)^2 := by
    simp only [G, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have lower : (∑ i ∈ I, (G i)^2) ≤
      ∑ p ∈ T ×ˢ T, (W ((p.1:ℤ)-(p.2:ℤ)).natAbs - t - L (p.1+p.2) + δ) := by
    calc
      _ = ∑ p ∈ T ×ˢ T, (∑ i ∈ I, A i p.1 * A i p.2) := by
        rw [Finset.sum_comm]
        simp only [prod]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
        exact pairs p.1 ha p.2 hb
  have tang : (∑ i ∈ I, 2*(c i*G i)) ≤
      ∑ i ∈ I, ((G i)^2+(c i)^2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (G i-c i)]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at tang
  have const (z : ℤ) : (∑ _p ∈ T ×ˢ T, z) = (T.card:ℤ)^2*z := by
    simp [Finset.card_product, sq, mul_assoc]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, const,
    difference_kernel T N bounded W, sum_kernel T N bounded L] at lower
  change _ - _ + 2*(∑ i ∈ I, c i*G i) ≤ _
  nlinarith only [tang,lower]

end Erdos28.FinsetCollision

#print axioms Erdos28.FinsetCollision.vector_gram_cut
