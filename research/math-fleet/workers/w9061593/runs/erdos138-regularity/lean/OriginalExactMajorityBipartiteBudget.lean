import Mathlib.Tactic

namespace E138Regularity.Higher.Majority

/-- At the finite optimum, the anchor obtained by double-counting
must be too large for any remaining inconsistent physical column. -/
theorem exact_bipartite_anchor_contradiction
    (X dX dY a r : ℚ) (size : 1<X) (degree : 1<dX) (amount : 1≤a)
    (factor : 0≤2*dX-X-1) (threshold : X-1<dY*(2*dX-X-1))
    (anchor : dY*(dX-1)≤a*(X-1))
    (edges : dX*a≤r*a+X-r) (oneWitness : r≤X-dX+1) : False := by
  have op := mul_lt_mul_of_pos_right threshold (sub_pos.mpr degree)
  have ap := mul_le_mul_of_nonneg_right anchor factor
  have strong : dX-1<a*(2*dX-X-1) := by
    by_contra! weak
    have cutoff := mul_le_mul_of_nonneg_right weak (sub_nonneg.mpr size.le)
    nlinarith only [op,ap,cutoff]
  have cap := mul_le_mul_of_nonneg_right oneWitness (sub_nonneg.mpr amount)
  nlinarith only [strong,edges,cap]

/-- The integer one above the first strict majority provides the margin,
uniformly over all dimensions and all original aspect ratios. -/
theorem physical_floor_majority_budget (X Y dX dY : ℕ) (order : X≤Y)
    (left : X/2+2≤dX) (right : Y/2+2≤dY) :
    X+1+2≤2*dX ∧ X<2*dY ∧
      (X:ℚ)-1<(dY:ℚ)*(2*(dX:ℚ)-X-1) := by
  have l : X+3≤2*dX := by omega
  have r : X<2*dY := by omega
  refine ⟨by omega,r,?_⟩
  have lc : (X:ℚ)+3≤2*(dX:ℚ) := by exact_mod_cast l
  have rc : (X:ℚ)<2*(dY:ℚ) := by exact_mod_cast r
  have h := mul_le_mul_of_nonneg_left (show (2:ℚ)≤2*(dX:ℚ)-X-1 by linarith)
    (Nat.cast_nonneg dY : (0:ℚ)≤dY)
  linarith

end E138Regularity.Higher.Majority
