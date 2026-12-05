import CanonicalLindstrom

namespace W91.LindstromProductEndpoint

private theorem card_lt (r m : ℕ) (hr : 0 < r) (hm : m ≤ r)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (((r+1)*m)^2)) (hS : IsSidon (A : Set ℕ)) :
    A.card < (r+1)*(m+1) := by
  by_contra! hbig
  have hrc : r < A.card :=
    lt_of_lt_of_le (Nat.lt_succ_self r)
      ((Nat.le_mul_of_pos_right (r+1) (Nat.zero_lt_succ m)).trans hbig)
  have hu := W91.CanonicalLindstrom.lag_bound (((r+1)*m)^2) r A hA hS hrc
  push_cast at hu
  have hkr : ((r:ℝ)+1)*((m:ℝ)+1) ≤ (A.card:ℝ) := by exact_mod_cast hbig
  have hmr : (m:ℝ) ≤ r := by exact_mod_cast hm
  have hrr : (0:ℝ) < r := by exact_mod_cast hr
  have hlow : (r:ℝ)*(r+1)*((m:ℝ)+1/2) ≤ (r:ℝ)*A.card-r*(r+1)/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hkr hrr.le]
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ (r:ℝ)*(r+1)*((m:ℝ)+1/2) by positivity) hlow 2
  have hpos : 0 < (r:ℝ)*(r+1)^2*((m:ℝ)*(r-m)+r/4) := by
    have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hmr)
    positivity
  nlinarith only [hu,hsq,hpos]

/-- If m<t, the square of tm supports fewer than t(m+1) Sidon marks.
The integer lag t−1 retains the strict endpoint even at m=t−1. -/
theorem product_endpoint (t m : ℕ) (ht : 2 ≤ t) (hm : m < t) :
    Finset.maxSidonSubsetCard (Finset.Icc 1 ((t*m)^2)) < t*(m+1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hpos : 0 < (r+1)*(m+1) := Nat.mul_pos (by omega) (by omega)
  have hu : Finset.maxSidonSubsetCard (Finset.Icc 1 (((r+1)*m)^2)) ≤ (r+1)*(m+1)-1 := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.sup_le
    intro A hA
    obtain ⟨ha,hs⟩ := Finset.mem_filter.mp hA
    have h := card_lt r m (by omega) (by omega) A (Finset.mem_powerset.mp ha) hs
    omega
  omega

end W91.LindstromProductEndpoint
