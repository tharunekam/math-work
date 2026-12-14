import FormalConjectures.ErdosProblems.«661»

namespace W32WeightedFrontier

-- Exact balancing identity for bucket occupancy k = r*a+t.
theorem bucket_remainder (r a t : ℤ) :
    r*(r*a*(a-1)+2*t*a)-(r*a+t)^2+r*(r*a+t)=t*(r-t) := by ring

theorem bucket_lower (r a t : ℤ) (ht : 0 ≤ t) (htr : t ≤ r) :
    (r*a+t)^2-r*(r*a+t) ≤ r*(r*a*(a-1)+2*t*a) := by
  have h := bucket_remainder r a t
  have hp : 0 ≤ t*(r-t) := mul_nonneg ht (sub_nonneg.mpr htr)
  linarith only [h, hp]

theorem weighted_cap (k A B S ell : ℝ) (hk : 0 < k)
    (hA : 0 < A-B/4)
    (h : k*(k*(A-B/4)) ≤ k*(S+ell)) :
    k ≤ (S+ell)/(A-B/4) := by
  apply (le_div_iff₀ hA).2
  by_contra! hn
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hn hk)

end W32WeightedFrontier
