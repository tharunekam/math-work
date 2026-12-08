import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.DiameterEndpoints

/-- On an open right semicircle the middle of three points in vertical order
has larger projection onto every direction (x,y) with x>0 than at least one
of the two outer points. -/
theorem middle_projection {bx by₁ cx cy ex ey ρ : ℝ}
    (hb : bx^2 + by₁^2 = ρ) (hc : cx^2 + cy^2 = ρ) (he : ex^2 + ey^2 = ρ)
    (cxpos : 0 < cx) (lower : by₁ < cy) (upper : cy < ey)
    (x y : ℝ) (right : 0 < x) :
    bx*x + by₁*y < cx*x + cy*y ∨ ex*x + ey*y < cx*x + cy*y := by
  let u := ey-cy
  let v := cy-by₁
  let s := u+v
  have hu : 0 < u := sub_pos.mpr upper
  have hv : 0 < v := sub_pos.mpr lower
  have hs : 0 < s := add_pos hu hv
  have mid : s*cy = u*by₁ + v*ey := by dsimp [s,u,v]; ring
  have line : (u*bx+v*ex)^2 + (s*cy)^2 + u*v*((bx-ex)^2+(by₁-ey)^2) = s^2*ρ := by
    rw [mid]
    calc
      _ = (u+v)*(u*(bx^2+by₁^2)+v*(ex^2+ey^2)) := by ring
      _ = s^2*ρ := by rw [hb,he]; dsimp [s]; ring
  have circ : (s*cx)^2+(s*cy)^2 = s^2*ρ := by
    rw [← hc]
    ring
  have sep : 0 < (by₁-ey)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (lower.trans upper).ne)
  have loss : 0 < u*v*((bx-ex)^2+(by₁-ey)^2) :=
    mul_pos (mul_pos hu hv) (add_pos_of_nonneg_of_pos (sq_nonneg _) sep)
  have square : (u*bx+v*ex)^2 < (s*cx)^2 := by linarith only [line,circ,loss]
  have horizontal : u*bx+v*ex < s*cx := by
    by_contra! bad
    have le := mul_self_le_mul_self (mul_pos hs cxpos).le bad
    simpa only [← pow_two] using (not_lt_of_ge le) (by simpa only [pow_two] using square)
  by_contra! bad
  have weighted := add_le_add (mul_le_mul_of_nonneg_left bad.1 hu.le)
    (mul_le_mul_of_nonneg_left bad.2 hv.le)
  have slope := mul_lt_mul_of_pos_right horizontal right
  have opposite : (s*cx)*x + (s*cy)*y ≤ (u*bx+v*ex)*x + (s*cy)*y := by
    calc
      _ = u*(cx*x+cy*y)+v*(cx*x+cy*y) := by dsimp [s]; ring
      _ ≤ u*(bx*x+by₁*y)+v*(ex*x+ey*y) := weighted
      _ = _ := by rw [mid]; ring
  linarith only [opposite,slope]

/-- A point with positive first coordinate lies strictly farther from one
of the outer sites than from the middle site. -/
theorem middle_strict_distance {bx by₁ cx cy ex ey ρ : ℝ}
    (hb : bx^2 + by₁^2 = ρ) (hc : cx^2 + cy^2 = ρ) (he : ex^2 + ey^2 = ρ)
    (cxpos : 0 < cx) (lower : by₁ < cy) (upper : cy < ey)
    (x y : ℝ) (right : 0 < x) :
    (cx-x)^2+(cy-y)^2 < (bx-x)^2+(by₁-y)^2 ∨
      (cx-x)^2+(cy-y)^2 < (ex-x)^2+(ey-y)^2 := by
  rcases middle_projection hb hc he cxpos lower upper x y right with h | h
  · left; nlinarith only [hb,hc,h]
  · right; nlinarith only [he,hc,h]

end Erdos132.DiameterEndpoints
#print axioms Erdos132.DiameterEndpoints.middle_strict_distance
