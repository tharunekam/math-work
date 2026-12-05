import CanonicalLindstrom

namespace W91.LindstromProductEndpoint

private theorem card_lt (t m s r : ℕ) (ht : 0 < t) (hs : 0 < s) (hr : 0 < r)
    (he : r+1=t*s) (hm : m ≤ s*r) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 ((t*m)^2)) (hS : IsSidon (A : Set ℕ)) :
    A.card < t*(m+s) := by
  by_contra! hbig
  have hrc : r < A.card := calc
    r < r+1 := Nat.lt_succ_self r
    _ = t*s := he
    _ ≤ t*(m+s) := Nat.mul_le_mul_left t (by omega)
    _ ≤ A.card := hbig
  have hu := W91.CanonicalLindstrom.lag_bound ((t*m)^2) r A hA hS hrc
  push_cast at hu
  have hkr : (t:ℝ)*((m:ℝ)+s) ≤ (A.card:ℝ) := by exact_mod_cast hbig
  have hmr : (m:ℝ) ≤ (s:ℝ)*r := by exact_mod_cast hm
  have her : (r:ℝ)+1=(t:ℝ)*s := by exact_mod_cast he
  have hrr : (0:ℝ) < r := by exact_mod_cast hr
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  have hsr : (0:ℝ) < s := by exact_mod_cast hs
  have hlow : (r:ℝ)*t*((m:ℝ)+(s:ℝ)/2) ≤ (r:ℝ)*A.card-r*(r+1)/2 := calc
    _ = (r:ℝ)*((t:ℝ)*((m:ℝ)+(s:ℝ)))-r*(r+1)/2 := by rw [her]; ring
    _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left hkr hrr.le) _
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ (r:ℝ)*t*((m:ℝ)+(s:ℝ)/2) by positivity) hlow 2
  have hpos : 0 < (r:ℝ)*(t:ℝ)^2*((m:ℝ)*((s:ℝ)*(r:ℝ)-(m:ℝ))+r*(s:ℝ)^2/4) := by
    have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hmr)
    positivity
  nlinarith only [hu,hsq,hpos]

/-- A starting surplus s can be tested at the multiplier t once m≤s(ts−1). -/
theorem product_endpoint_surplus (t m s : ℕ) (hts : 2 ≤ t*s) (hm : m ≤ s*(t*s-1)) :
    Finset.maxSidonSubsetCard (Finset.Icc 1 ((t*m)^2)) < t*(m+s) := by
  have ht : 0 < t := by
    by_contra! hz
    have he : t=0 := by omega
    simp [he] at hts
  have hs : 0 < s := by
    by_contra! hz
    have he : s=0 := by omega
    simp [he] at hts
  have hpos : 0 < t*(m+s) := Nat.mul_pos ht (by omega)
  have hu : Finset.maxSidonSubsetCard (Finset.Icc 1 ((t*m)^2)) ≤ t*(m+s)-1 := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.sup_le
    intro A hA
    obtain ⟨ha,hSidon⟩ := Finset.mem_filter.mp hA
    have h := card_lt t m s (t*s-1) ht hs (by omega) (by omega) hm A
      (Finset.mem_powerset.mp ha) hSidon
    omega
  omega

/-- At s=1 the endpoint includes m=t−1. -/
theorem product_endpoint (t m : ℕ) (ht : 2 ≤ t) (hm : m < t) :
    Finset.maxSidonSubsetCard (Finset.Icc 1 ((t*m)^2)) < t*(m+1) := by
  apply product_endpoint_surplus
  · simpa only [Nat.mul_one] using ht
  · simpa only [Nat.mul_one,Nat.one_mul] using (show m ≤ t-1 by omega)

end W91.LindstromProductEndpoint
