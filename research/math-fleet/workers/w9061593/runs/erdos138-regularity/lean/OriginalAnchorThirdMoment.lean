import Mathlib

namespace E138Regularity.PhysicalProbeSampling
open Finset
open scoped BigOperators

/-- A direct third-moment bound for the mass of ordered distinct
original anchor pairs. It needs no iteration or rounding of counts. -/
theorem distinct_anchor_third_moment {X : Type*} [Fintype X] (u : X → ℝ) {d J : ℝ}
    (d0 : 0≤d) (j0 : 0≤J) (low : ∀ x, 0≤u x) (high : ∀ x, u x≤J)
    (mass : (Fintype.card X:ℝ)*(d*J)≤∑ x, u x) (room : 2≤d^3*J) :
    (d^3/2)*(Fintype.card X:ℝ)*J^3≤∑ x, (u x)^2*(u x-1) := by
  let v := d*J
  have vn : 0≤v := mul_nonneg d0 j0
  have point (x : X) : 3*v^2*u x-(2*v^3+J^2)≤(u x)^2*(u x-1) := by
    have cube := mul_nonneg (sq_nonneg (u x-v)) (show 0≤u x+2*v by linarith only [low x,vn])
    have sq := mul_nonneg (sub_nonneg.mpr (high x)) (add_nonneg j0 (low x))
    nlinarith only [cube,sq]
  have summed := Finset.sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_sub_distrib,←mul_sum] at summed
  simp only [sum_const,card_univ,nsmul_eq_mul] at summed
  have combined := mul_le_mul_of_nonneg_left mass (show 0≤3*v^2 by positivity)
  have reserve := mul_le_mul_of_nonneg_right room (sq_nonneg J)
  have half : 2*J^2≤v^3 := by dsimp only [v]; nlinarith only [reserve]
  have count := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (Fintype.card X) : (0:ℝ)≤Fintype.card X)
  calc
    _ = (Fintype.card X:ℝ)*v^3/2 := by dsimp only [v]; ring
    _ ≤ 3*v^2*(∑ x, u x)-(Fintype.card X:ℝ)*(2*v^3+J^2) := by
      change 3*v^2*((Fintype.card X:ℝ)*v)≤_ at combined
      nlinarith only [combined,count]
    _ ≤ _ := summed

end E138Regularity.PhysicalProbeSampling
