import Mathlib

/-! Arithmetic for the odd-base partial-fiber construction. -/
namespace Erdos552.OddPartialFiber

theorem neighbor_pair_bounds (t s j : ℕ) (hs : s+2 ≤ t) (hj : j<t) :
    let l := 2*t+3+2*s
    let a := s+2+j
    let b := a+t
    a<b ∧ b<l ∧ s+1<b-a ∧ s+1<l-(b-a) := by
  dsimp
  omega

theorem nonneighbor_pair_bounds (t s j : ℕ) (hs : s+2 ≤ t)
    (hj : 1 ≤ j) (hj' : j ≤ s+1) :
    let l := 2*t+3+2*s
    let a := j
    let b := l-(s+2-j)
    a<b ∧ b<l ∧ s+1<b-a ∧ s+1<l-(b-a) := by
  dsimp
  omega

theorem full_band (k c Q : ℤ) (hk : 0 ≤ k) (hc : 2 ≤ c)
    (hlo : k+c+3 ≤ Q) (hhi : Q ≤ k+2*c+1) :
    (k+1)*Q ≤ (k+c+1)^2 ∧ (k+c+3)^2 ≤ Q^2 := by
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ k+1 by omega) (sub_nonneg.mpr hhi), sq_nonneg c]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ Q+(k+c+3) by omega)]

end Erdos552.OddPartialFiber

#print axioms Erdos552.OddPartialFiber.neighbor_pair_bounds
#print axioms Erdos552.OddPartialFiber.nonneighbor_pair_bounds
#print axioms Erdos552.OddPartialFiber.full_band
