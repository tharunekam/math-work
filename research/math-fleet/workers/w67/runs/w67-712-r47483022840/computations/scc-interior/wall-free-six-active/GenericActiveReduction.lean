import Mathlib

namespace FleetHelpers.GenericActiveReduction

theorem positive_incoming {r m i eps : ℝ} (hm : 0 ≤ m) (he : 0 < eps)
    (h : 6*i=3*r^2+8*m+eps) : 0 < i := by
  nlinarith only [h,hm,he,sq_nonneg r]

theorem perturbed_radial {s z price : ℝ} (h : 3*s-6*z = -price) :
    s=2*z-price/3 := by linarith

theorem priced_half_moment {s z price gap : ℝ} (h : 3*s-6*z = -price)
    (hs : s ≤ 1-gap) (hp : price < 3*gap) : z < 1/2 := by linarith

theorem three_active_side {n k : ℕ} (hs : 4 ≤ n) (h : n ≤ 2^k-1) :
    3 ≤ k := by
  by_contra! bad
  interval_cases k <;> norm_num at h <;> omega

theorem private_atom_floor {volume mass covered : ℝ} (h : 11/5 < volume)
    (hcover : covered ≤ 2) (hs : volume ≤ mass+covered) : 1/5 < mass := by linarith

theorem disjoint_signatures {first second third total : ℝ}
    (h1 : first ≤ 1) (h2 : second ≤ 1) (h3 : third ≤ 1)
    (ht : 2*total ≤ first+second+third) : total ≤ 3/2 := by linarith

def extensionCount : ℕ :=
  (Finset.range 5).sum (fun i => (Finset.range 5).sum
    (fun j => Nat.choose 4 i * Nat.choose 4 j * 2^(i*j)))

theorem extension_count_exact : extensionCount = 113855 := by decide +kernel
theorem three_core_count : 3*extensionCount = 341565 := by
  norm_num [extension_count_exact]

end FleetHelpers.GenericActiveReduction
