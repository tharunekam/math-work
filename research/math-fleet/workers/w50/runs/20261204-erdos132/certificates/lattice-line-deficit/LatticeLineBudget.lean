import Mathlib

namespace Erdos132.LatticeLineBudget

/-- A form with no asymptotic notation. The hypotheses separate the
per-coset divisor estimate from the population of the marked line. -/
theorem survival {n j g H Z R old P : ℝ} (jpos : 0<j) (nj : j≤n)
    (gpos : 1≤g) (hh : 0≤H) (rr : 0≤R)
    (marks : j-1≤old) (outside : old≤R+P)
    (energy : j^2*g≤Z*(2*j+H*(g-1)))
    (budget : R<j-1 → 2*Z≤3*n)
    (remaining : P≤4*H*g ∨ P^2≤H*n) :
    j-1≤R+4*Real.sqrt (H*n) := by
  let v := Real.sqrt (H*n)
  have np : 0≤n := (le_of_lt jpos).trans nj
  have root : v^2=H*n := Real.sq_sqrt (mul_nonneg hh np)
  have vp : 0≤v := Real.sqrt_nonneg _
  by_cases enough : j-1≤R
  · linarith
  have z := budget (lt_of_not_ge enough)
  by_cases small : j≤4*v
  · linarith
  have big : 4*v<j := lt_of_not_ge small
  have sq : 16*(H*n)≤j^2 := by
    have comp := mul_nonneg (sub_nonneg.mpr big.le) (show 0≤j+4*v by linarith)
    nlinarith only [comp,root]
  have gp : 0≤g := by linarith
  have den : 0≤2*j+H*(g-1) := add_nonneg (by positivity) (mul_nonneg hh (sub_nonneg.mpr gpos))
  have scaled := mul_le_mul_of_nonneg_right z den
  have dominate := mul_le_mul_of_nonneg_right sq gp
  have jg : j*g≤4*n := by
    by_contra! bad
    have pin := mul_pos jpos (sub_pos.mpr bad)
    nlinarith only [pin,energy,scaled,dominate,mul_nonneg hh np,mul_nonneg jpos.le np]
  have deficit : P≤4*v := by
    by_contra! bad
    have pp : 0<P := by linarith
    rcases remaining with cap|cap
    · have times := mul_le_mul_of_nonneg_right cap jpos.le
      have gt := mul_pos (sub_pos.mpr bad) jpos
      have vs := mul_le_mul_of_nonneg_left big.le (show 0≤4*v by linarith)
      have rows := mul_le_mul_of_nonneg_left jg (show 0≤4*H by positivity)
      nlinarith only [times,gt,vs,rows,root]
    · have sqP := mul_pos (sub_pos.mpr bad) (show 0<P+4*v by linarith)
      nlinarith only [sqP,cap,root,sq_nonneg v]
  change j-1≤R+4*v
  linarith

#print axioms survival

end Erdos132.LatticeLineBudget