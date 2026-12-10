import Mathlib

open scoped BigOperators
namespace Erdos552

/-- A symmetric hollow integral form has even sum on a finite square. -/
theorem parity_packing_hollow_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ι → ℤ)
    (hsym : ∀ i j, a i j = a j i) (hdiag : ∀ i, a i i = 0) :
    ∃ t : ℤ, (∑ i ∈ s, ∑ j ∈ s, a i j) = 2 * t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + ∑ j ∈ s, a i j, ?_⟩
    simp only [Finset.sum_insert hi, hdiag, zero_add, Finset.sum_add_distrib]
    rw [ht]
    have he : (∑ j ∈ s, a j i) = ∑ j ∈ s, a i j :=
      Finset.sum_congr rfl (fun j _ => hsym j i)
    rw [he]
    ring

/-- A nonzero integral vector of coordinate sum zero costs at least two. -/
theorem parity_packing_energy {ι : Type*} [Fintype ι]
    (z : ι → ℤ) (hz : ∑ i, z i = 0) (hn : ∃ i, z i ≠ 0) :
    2 ≤ ∑ i, (z i)^2 := by
  classical
  obtain ⟨i, hi⟩ := hn
  have aux : ∀ (v : ι → ℤ), (∑ j, v j = 0) → 0 < v i →
      2 ≤ ∑ j, (v j)^2 := by
    intro v hv hp
    have hnon : ∀ j : ι, 0 ≤ (v j)^2 + v j := by
      intro j
      by_cases h : 0 ≤ v j
      · nlinarith [sq_nonneg (v j)]
      · have h' : v j + 1 ≤ 0 := by omega
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (show v j ≤ 0 by omega) h']
    have hlarge : 2 ≤ (v i)^2 + v i := by
      have h1 : 0 ≤ v i - 1 := by omega
      have h2 : 0 ≤ v i + 2 := by omega
      nlinarith [mul_nonneg h1 h2]
    have hsum : (v i)^2 + v i ≤ ∑ j, ((v j)^2 + v j) :=
      Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, hv, add_zero] at hsum
    exact hlarge.trans hsum
  by_cases hp : 0 < z i
  · exact aux z hz hp
  · have hneg : 0 < -z i := by omega
    have hsum : ∑ j, -z j = 0 := by simp [Finset.sum_neg_distrib, hz]
    have h := aux (fun j => -z j) hsum hneg
    simpa using h

/-- The odd weighted parity condition prevents a constant incidence image. -/
theorem parity_packing_weighted_gap {ι : Type*} [Fintype ι]
    (w z : ι → ℤ) (q a b : ℤ)
    (hz : ∑ i, z i = 0)
    (he : ∑ i, w i * (z i + q) = 2 * a)
    (ho : (∑ i, w i) * q = 2 * b + 1) :
    2 ≤ ∑ i, (z i)^2 := by
  apply parity_packing_energy z hz
  by_contra! h
  have he' : (∑ i, w i * q) = 2 * a := by simpa [h] using he
  rw [← Finset.sum_mul, ho] at he'
  omega

/-- Exact order band for the odd-cell affine candidate. -/
theorem parity_packing_h2_band (k c : ℤ) (hk : 0 < k)
    (h : (c+1)^2 ≤ k) :
    (k+c+1)^2 ≤ k*(k+2*c+3) ∧ k*(k+2*c+3) < (k+c+3)^2 := by
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (c+3)]

end Erdos552

#print axioms Erdos552.parity_packing_hollow_sum
#print axioms Erdos552.parity_packing_energy
#print axioms Erdos552.parity_packing_weighted_gap
#print axioms Erdos552.parity_packing_h2_band
