import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import RegularChordGaps

namespace Erdos132.OddPolygonGapGeometry

noncomputable def phase (θ : ℝ) (j : ℤ) : ℝ := (2*(j:ℝ)-1)*θ
noncomputable def gap (θ : ℝ) (j : ℤ) : ℝ := Real.sin (phase θ j)

/-- The gaps in the ordered squared chord lengths, up to the common
factor four times the sine of the half-step. -/
theorem step (θ : ℝ) (j : ℤ) :
    2*Real.cos (2*θ)*gap θ j=gap θ (j-1)+gap θ (j+1) := by
  have l : phase θ (j-1)=phase θ j-2*θ := by simp [phase]; ring
  have r : phase θ (j+1)=phase θ j+2*θ := by simp [phase]; ring
  simp only [gap,l,r,Real.sin_sub,Real.sin_add]
  ring

theorem gap_product (a d : ℝ) :
    Real.sin a^2-Real.sin (a-d)*Real.sin (a+d)=Real.sin d^2 := by
  have h : 1-Real.cos d^2=Real.sin d^2 := by linarith only [Real.sin_sq_add_cos_sq d]
  calc
    _ = Real.sin a^2*(1-Real.cos d^2)+Real.cos a^2*Real.sin d^2 := by
      rw [Real.sin_sub,Real.sin_add]; ring
    _ = (Real.sin a^2+Real.cos a^2)*Real.sin d^2 := by rw [h]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem strict_shift (θ : ℝ) (pos : 0<θ) (small : 2*θ<Real.pi) :
    Real.sin θ * Real.sin (5*θ) < Real.sin (3*θ)^2 := by
  have h := gap_product (3*θ) (2*θ)
  rw [show 3*θ-2*θ=θ by ring,show 3*θ+2*θ=5*θ by ring] at h
  have g := Real.sin_pos_of_pos_of_lt_pi (show 0<2*θ by linarith) small
  nlinarith only [h,sq_pos_of_pos g]

/-- Deleting the low or high endpoint and reversing the remaining gap
sequence cannot match the old positive chord spectrum. -/
theorem reverse_obstructions (θ : ℝ) (pos : 0<θ) (small : 4*θ<Real.pi/2) :
    Real.sin (2*θ)<Real.sin (3*θ) ∧
    Real.sin (3*θ)*Real.sin θ < Real.sin (2*θ)*Real.sin (4*θ) := by
  have mono {a b : ℝ} (ha : 0≤a) (ab : a<b) (hb : b≤4*θ) : Real.sin a<Real.sin b := by
    apply Real.strictMonoOn_sin _ _ ab
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
  have s12 : Real.sin θ<Real.sin (2*θ) := mono pos.le (by linarith) (by linarith)
  have s23 : Real.sin (2*θ)<Real.sin (3*θ) := mono (by linarith) (by linarith) (by linarith)
  have s34 : Real.sin (3*θ)<Real.sin (4*θ) := mono (by linarith) (by linarith) (by linarith)
  have s1 : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi pos (by linarith [Real.pi_pos])
  refine ⟨s23,?_⟩
  calc
    _ < Real.sin (4*θ)*Real.sin θ := mul_lt_mul_of_pos_right s34 s1
    _ < Real.sin (4*θ)*Real.sin (2*θ) :=
      mul_lt_mul_of_pos_left s12 (((s1.trans s12).trans s23).trans s34)
    _ = _ := mul_comm _ _

/-- Every internal deletion merges two positive successive gaps and
breaks the unmodified recurrence at or next to the merged position. -/
theorem interior_merge (θ : ℝ) (j : ℤ) (p : 0<gap θ j+gap θ (j+1)) :
    2*Real.cos (2*θ)*(gap θ j+gap θ (j+1)) ≠ gap θ (j-1)+gap θ (j+2) := by
  intro eq
  have l := step θ j
  have r := step θ (j+1)
  rw [show j+1-1=j by omega,show j+1+1=j+2 by omega] at r
  rw [mul_add] at eq
  linarith only [l,r,eq,p]

end Erdos132.OddPolygonGapGeometry
#print axioms Erdos132.OddPolygonGapGeometry.step
#print axioms Erdos132.OddPolygonGapGeometry.gap_product
#print axioms Erdos132.OddPolygonGapGeometry.strict_shift
#print axioms Erdos132.OddPolygonGapGeometry.reverse_obstructions
#print axioms Erdos132.OddPolygonGapGeometry.interior_merge
