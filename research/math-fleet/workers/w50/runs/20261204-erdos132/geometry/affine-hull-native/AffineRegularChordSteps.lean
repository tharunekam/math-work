import AffineOddChordGap
import AffineEvenChordGap
import AffineHexLensContacts
import AffineHexContactBudget

namespace Erdos132.AffineHull
open Real

theorem odd_step_phases {m θ : ℝ} (angle : (2*m+1)*θ=π) :
    sin (m*θ)=cos (θ/2) ∧ sin ((m-1)*θ)=cos (3*θ/2) := by
  have first : m*θ = π/2 - θ/2 := by nlinarith [angle]
  have second : (m-1)*θ = π/2 - 3*θ/2 := by nlinarith [angle]
  constructor
  · rw [first,sin_pi_div_two_sub]
  · rw [second,sin_pi_div_two_sub]

/-- Literal odd step factors from the regular (2m+1)-gon, after an arbitrary
invertible diagonal stretch with the two maximal outer directions tied. -/
theorem odd_step_chord_comparison {m θ A B : ℝ} (order : 2 ≤ m)
    (angle : (2*m+1)*θ=π) (hB : 0 < B) (hBA : B ≤ A) :
    2*sin ((m-1)*θ)*sqrt (stretchSq A B (θ/2)) <
      2*sin (m*θ)*sqrt (stretchSq A B (3*θ/2)) := by
  have positive : 0 < θ := by
    by_contra! opposite
    have sign := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*m+1) opposite
    linarith [pi_pos]
  have cap : 3*θ/2≤π/2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*m-2) positive.le]
  obtain ⟨outer,inner⟩ := odd_step_phases angle
  rw [inner,outer]
  exact odd_tied_chords hB hBA positive cap

theorem even_step_phases {m θ : ℝ} (angle : m*θ=π/2) :
    sin ((m-2)*θ)=cos (2*θ) ∧ sin ((m-1)*θ)=cos θ := by
  have first : (m-2)*θ = π/2 - 2*θ := by nlinarith [angle]
  have second : (m-1)*θ = π/2 - θ := by nlinarith [angle]
  constructor
  · rw [first,sin_pi_div_two_sub]
  · rw [second,sin_pi_div_two_sub]

/-- Actual (m−2) and (m−1) chord factors in a regularly sampled linear image. -/
theorem even_step_chord_comparison {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (x : ℝ) {m θ : ℝ} (order : 3 ≤ m) (angle : m*θ=π/2)
    (nonzero : 0 < ‖direction u v x‖) :
    2*sin ((m-2)*θ)*‖direction u v x‖ <
      2*sin ((m-1)*θ)*max ‖direction u v (x+θ)‖ ‖direction u v (x-θ)‖ := by
  have positive : 0 < θ := by
    by_contra! opposite
    have sign := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ m) opposite
    linarith [pi_pos]
  have cap : θ ≤ π/2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ m-1) positive.le]
  obtain ⟨two,one⟩ := even_step_phases angle
  rw [two,one]
  exact even_neighboring_chords u v x θ positive cap nonzero

theorem tied_hexagon_rectangle {A B d : ℝ} (long : sqrt 3*A=d) (short : 2*B=d) :
    sqrt 3/2*A=d/2 ∧ B/2=d/4 ∧ B=d/2 := by
  constructor
  · nlinarith only [long]
  constructor <;> linarith only [short]

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.odd_step_phases
#print axioms Erdos132.AffineHull.odd_step_chord_comparison
#print axioms Erdos132.AffineHull.even_step_phases
#print axioms Erdos132.AffineHull.even_step_chord_comparison
#print axioms Erdos132.AffineHull.tied_hexagon_rectangle
