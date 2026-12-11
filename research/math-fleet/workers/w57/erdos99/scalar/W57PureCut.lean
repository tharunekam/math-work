import Mathlib

namespace W57.PureCut

/-- Exact squared-length variation in coordinates (u,v), for z=t*v-c*t^2*u. -/
theorem squared_variation (a b c t : ℝ) :
    (a-c*t^2)^2+(b+t)^2-(a^2+b^2) =
      2*b*t+(1-2*c*a)*t^2+c^2*t^4 := by
  ring

/-- There is an acceleration coefficient compatible with a unit contact
and a neutral diameter constraint. -/
theorem acceleration_exists (D : ℝ) (hD : 1 < D) :
    ∃ c : ℝ, 0 < c ∧ 2*c < 1 ∧ 1 < 2*D*c := by
  have hDp : 0 < D := by linarith
  have hl : 1 / (2*D) < (1:ℝ)/2 := by
    apply (div_lt_iff₀ (show 0 < 2*D by positivity)).2
    nlinarith
  let c : ℝ := (1/(2*D)+1/2)/2
  have hlo : 1/(2*D) < c := by dsimp [c]; linarith
  have hhi : c < 1/2 := by dsimp [c]; linarith
  have hc : 0 < c := lt_trans (by positivity) hlo
  have hd := (div_lt_iff₀ (show 0 < 2*D by positivity)).1 hlo
  exact ⟨c,hc,by linarith,by nlinarith⟩

theorem neutral_contact_lengthens (c t : ℝ) (hc : 2*c < 1)
    (ht : 0 < t) :
    0 < (1-2*c)*t^2+c^2*t^4 := by
  have h1 : 0 < (1-2*c)*t^2 :=
    mul_pos (by linarith) (by positivity)
  have h2 : 0 ≤ c^2*t^4 := by positivity
  linarith

theorem neutral_diameter_shortens (D c t : ℝ) (ht : 0 < t)
    (hsmall : c^2*t^2 < 2*D*c-1) :
    (1-2*D*c)*t^2+c^2*t^4 < 0 := by
  have h : 0 < (2*D*c-1-c^2*t^2)*t^2 :=
    mul_pos (by linarith) (by positivity)
  nlinarith

theorem strict_first_order_shortens (a b c t : ℝ) (ht : 0 < t)
    (hsmall : t*(1-2*c*a+c^2*t^2) < -2*b) :
    2*b*t+(1-2*c*a)*t^2+c^2*t^4 < 0 := by
  have h : 0 < (-2*b-t*(1-2*c*a+c^2*t^2))*t :=
    mul_pos (by linarith) ht
  nlinarith

end W57.PureCut
