import Mathlib

namespace Erdos552

/-- Both mixed projective directions would create an entry of absolute value two. -/
theorem rank_two_direction_conflict (b c u v : ℤ)
    (hb : b=1 ∨ b = -1) (hc : c = -b)
    (hv : v=1 ∨ v = -1) (hd : u+b*v=0)
    (hl : -1 ≤ u+c*v) (hu : u+c*v ≤ 1) : False := by
  rcases hb with h | h <;> rcases hv with k | k <;>
    subst b <;> subst v <;> simp_all <;> linarith

/-- Six active fibers force small original degree via the clean-neighbor count. -/
theorem rank_two_small_support (d f s a : ℕ)
    (hf : f ≤ 6) (hs : s + 1 ≤ f) (ha : a ≤ 2 * (s - 1))
    (hd : d ≤ f + a) (hp : 1 ≤ s) : d ≤ 14 := by
  omega

/-- A lone single-edge block is inconsistent with equal original degrees. -/
theorem rank_two_no_single (d m s : ℕ) (hs : s≤1)
    (h : 2*d=2*m+s) : s=0 := by
  omega

/-- The valuation and alternating-rank bounds imply divisibility by four. -/
theorem rank_two_mod2_gap (n r v : ℕ) (hv : 2*v=n)
    (hu : 2*r≤n) (hl : n≤r+v) (he : r%2=0) : n%4=0 := by
  omega

/-- Once ranks zero and two are excluded, the even-rank budget starts at four. -/
theorem rank_two_nullity_gap (r h n : ℕ) (hr : r%4=2)
    (hk : (r-h)%2=0) (hle : h≤r) (hz : h≠0)
    (ht : h≠2) (hc : h≤n) : 4≤h ∧ 4≤n := by
  omega

/-- An infinite nearest-square order progression has two modulo four fibers. -/
theorem rank_two_midband_progression (q : ℕ) :
    ((16*q+14)^2+(16*q+14)/2+1)%8=4 := by
  have hdiv : (16*q+14)/2=8*q+7 := by omega
  rw [hdiv]
  have h : (16*q+14)^2+(8*q+7)+1=8*(32*q^2+57*q+25)+4 := by ring
  rw [h]
  omega

end Erdos552

#print axioms Erdos552.rank_two_direction_conflict
#print axioms Erdos552.rank_two_small_support
#print axioms Erdos552.rank_two_no_single
#print axioms Erdos552.rank_two_mod2_gap
#print axioms Erdos552.rank_two_nullity_gap
#print axioms Erdos552.rank_two_midband_progression
