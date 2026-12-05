import TubeWitnessCore
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VegaCycleTubes

noncomputable def slotValue (j : Nat) : ℝ :=
  (numerator j : ℝ) / (denominator j : ℝ)

def targetCoefficients : Nat → ℤ × ℤ × ℤ
  | 0 => (338, -416, 328)
  | 1 => (0, 260, 40)
  | 2 => (338, -286, 248)
  | 3 => (338, -676, 588)
  | 4 => (0, 390, -140)
  | _ => (0, 0, 0)

/-- Polarization of (A+B*t+C*t²)/16900, in unordered edge-weight units. -/
noncomputable def polarizedTarget (k : Nat) (s t : ℝ) : ℝ :=
  let d := targetCoefficients k
  ((d.1 : ℝ) + (d.2.1 : ℝ)*(s+t)/2 + (d.2.2 : ℝ)*s*t)/16900

theorem denominator_positive (j : Nat) : 0 < denominator j := by
  rcases j with _ | (_ | (_ | (_ | j))) <;> exact Nat.zero_lt_succ _

theorem real_denominator_positive (j : Nat) : 0 < (denominator j : ℝ) := by
  exact_mod_cast denominator_positive j

theorem slotValue_mul_denominator (j : Nat) :
    slotValue j * (denominator j : ℝ) = (numerator j : ℝ) :=
  div_mul_cancel₀ _ (real_denominator_positive j).ne'

private theorem slots_increasing : ∀ a b : Fin 5, a.val < b.val →
    numerator a.val * denominator b.val < numerator b.val * denominator a.val := by decide

theorem slotValue_lt {lo hi : Nat} (h : lo < hi) (h4 : hi ≤ 4) :
    slotValue lo < slotValue hi := by
  apply (div_lt_div_iff₀ (real_denominator_positive lo) (real_denominator_positive hi)).2
  exact_mod_cast slots_increasing ⟨lo,by omega⟩ ⟨hi,by omega⟩ h

theorem slotValue_nonneg (j : Nat) : 0 ≤ slotValue j :=
  div_nonneg (Nat.cast_nonneg _) (real_denominator_positive j).le

private theorem slot_bounded : ∀ j : Fin 5, numerator j.val ≤ denominator j.val := by decide

theorem slotValue_le_one {j : Nat} (hj : j ≤ 4) : slotValue j ≤ 1 := by
  apply (div_le_iff₀ (real_denominator_positive j)).2
  rw [one_mul]
  exact_mod_cast slot_bounded ⟨j,by omega⟩

private theorem nonnegative_capacity_subtraction : ∀ j : Fin 5,
    16 * numerator j.val ≤ 26 * denominator j.val := by decide

/-- Each finite capacity vector is exactly the real interpolation between the
balanced five-cycle mask and the uniform distribution on the thirteen vertices. -/
theorem cap_normalized (mask j i : Nat) (hj : j ≤ 4) :
    (cap mask j i : ℝ)/(130*(denominator j : ℝ)) =
      (1-slotValue j)*(if bit mask i then (1:ℝ)/5 else 0) + slotValue j/13 := by
  have hs := slotValue_mul_denominator j
  have hn := nonnegative_capacity_subtraction ⟨j,by omega⟩
  change 16*numerator j ≤ 26*denominator j at hn
  apply (div_eq_iff (mul_ne_zero (by norm_num) (real_denominator_positive j).ne')).2
  cases hb : bit mask i <;> simp [cap,hb,Nat.cast_sub hn] <;> nlinarith only [hs]

private theorem cast_primitive_add (a b : Nat) : (Nat.add a b : ℝ) = (a : ℝ) + (b : ℝ) :=
  Nat.cast_add a b

private theorem cast_primitive_mul (a b : Nat) : (Nat.mul a b : ℝ) = (a : ℝ) * (b : ℝ) :=
  Nat.cast_mul a b

private theorem matched_integer_coefficients {k l r v : Nat}
    (h : VegaCycleTubes.matches k l r v = true) :
    (v : ℝ) =
      2*((targetCoefficients k).1 : ℝ)*(denominator l : ℝ)*(denominator r : ℝ) +
      ((targetCoefficients k).2.1 : ℝ)*
        ((numerator l : ℝ)*(denominator r : ℝ) + (numerator r : ℝ)*(denominator l : ℝ)) +
      2*((targetCoefficients k).2.2 : ℝ)*(numerator l : ℝ)*(numerator r : ℝ) := by
  rcases k with _ | (_ | (_ | (_ | (_ | k))))
  all_goals simp only [VegaCycleTubes.matches,Nat.beq_eq,Bool.false_eq_true] at h
  all_goals
    have hc := congrArg (fun n : Nat => (n : ℝ)) h
    simp only [cast_primitive_add, cast_primitive_mul, Nat.cast_ofNat] at hc
    norm_num [targetCoefficients] <;> nlinarith only [hc]

/-- A finite ordered mixed witness, divided by two and both vector scales, is
the real polarization of the specified global unordered cost polynomial. -/
theorem matches_polarizedTarget {k l r v : Nat} (h : VegaCycleTubes.matches k l r v = true) :
    (v : ℝ)/(2*(130*(denominator l : ℝ))*(130*(denominator r : ℝ))) =
      polarizedTarget k (slotValue l) (slotValue r) := by
  have hl := (real_denominator_positive l).ne'
  have hr := (real_denominator_positive r).ne'
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hl))
    (mul_ne_zero (by norm_num) hr))).2
  rw [matched_integer_coefficients h]
  rw [← slotValue_mul_denominator l, ← slotValue_mul_denominator r]
  unfold polarizedTarget
  ring

theorem polarizedTarget_diagonal (k : Nat) (t : ℝ) :
    polarizedTarget k t t =
      (((targetCoefficients k).1 : ℝ) + ((targetCoefficients k).2.1 : ℝ)*t +
        ((targetCoefficients k).2.2 : ℝ)*t^2)/16900 := by
  unfold polarizedTarget
  ring

end VegaCycleTubes
#print axioms VegaCycleTubes.slotValue_lt
#print axioms VegaCycleTubes.cap_normalized
#print axioms VegaCycleTubes.matches_polarizedTarget
#print axioms VegaCycleTubes.polarizedTarget_diagonal
