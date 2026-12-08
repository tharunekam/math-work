import FiniteFresnel
import LogWindowPhase
import ShiftedLogDual

namespace Fleet687.ClassicalPairs
open Set MeasureTheory

/-- A change of variable x=P*y extracts the common Jacobian and the constant
unit from a sharp interval Fourier mode. -/
private theorem scale_window_mode (F : ℝ → ℂ) (g : ℝ → ℝ) (phase : ℂ) {a b : ℕ}
    (k : ℤ) {P : ℝ} (pp : 0 < P)
    (localPhase : ∀ x ∈ uIcc (a:ℝ) b, windowChar k x * F x = phase*cisPhase (g (x/P))) :
    windowMode a b F k = phase*(P • ∫ y in (a:ℝ)/P..(b:ℝ)/P, cisPhase (g y)) := by
  unfold windowMode
  rw [intervalIntegral.integral_congr localPhase,intervalIntegral.integral_const_mul]
  exact congrArg (fun t : ℂ ↦ phase*t)
    (intervalIntegral.integral_comp_div (fun y ↦ cisPhase (g y)) pp.ne')

private theorem windowChar_phase (k : ℤ) (x : ℝ) :
    windowChar k x = cisPhase (-(2*Real.pi)*(k:ℝ)*x) := by
  simp only [windowChar,AddCircle.fourier_coe_apply,cisPhase]
  congr 1
  push_cast
  ring

theorem physical_log_mode {T P : ℝ} (tp : 0 < T) (pp : 0 < P) {a b : ℕ}
    (a1 : 1 ≤ a) (ab : a ≤ b) (k : ℤ) :
    windowMode a b (windowLog T) k =
      cisPhase ((2*Real.pi*T)*Real.log P)*
        (P • ∫ y in (a:ℝ)/P..(b:ℝ)/P, cisPhase ((2*Real.pi*T)*(Real.log y-(P/T*k)*y))) := by
  apply scale_window_mode
  · exact pp
  intro x hx
  rw [uIcc_of_le (by exact_mod_cast ab)] at hx
  have x1 : 1 ≤ x := le_trans (by exact_mod_cast a1 : (1:ℝ) ≤ a) hx.1
  have xp : 0 < x := by linarith
  rw [windowChar_phase,windowLog,max_eq_right (by linarith),←cisPhase_add,←cisPhase_add,
    Real.log_div xp.ne' pp.ne']
  congr 1
  field_simp [tp.ne',pp.ne'] <;> ring

/-- The correlation is written with a positive slope. Conjugating the
correlation reverses its phase and preserves its norm. -/
noncomputable def shiftedWindow (T s x : ℝ) : ℂ :=
  cisPhase ((2*Real.pi*T)*(Real.log (max (1/2) x)-Real.log (max (1/2) (x+s))))

theorem shiftedWindow_continuous (T s : ℝ) : Continuous (shiftedWindow T s) := by
  have lg (d : ℝ) : Continuous (fun x : ℝ ↦ Real.log (max (1/2) (x+d))) :=
    (continuous_const.max (continuous_id.add continuous_const)).log (fun x ↦
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)).ne')
  have base : Continuous (fun x : ℝ ↦ Real.log (max (1/2) x)) := by simpa using lg 0
  have translated := lg s
  unfold shiftedWindow cisPhase
  fun_prop

theorem physical_shifted_mode {T P s : ℝ} (tp : 0 < T) (pp : 0 < P) (sp : 0 < s)
    {a b : ℕ} (a1 : 1 ≤ a) (ab : a ≤ b) (k : ℤ) :
    windowMode a b (shiftedWindow T s) k =
      P • ∫ y in (a:ℝ)/P..(b:ℝ)/P,
        cisPhase ((2*Real.pi*T*(s/P))*(shiftedLog (s/P) y-(P/(T*(s/P))*k)*y)) := by
  rw [←one_mul (P • ∫ y in (a:ℝ)/P..(b:ℝ)/P,
    cisPhase ((2*Real.pi*T*(s/P))*(shiftedLog (s/P) y-(P/(T*(s/P))*k)*y)))]
  apply scale_window_mode
  · exact pp
  intro x hx
  rw [uIcc_of_le (by exact_mod_cast ab)] at hx
  have x1 : 1 ≤ x := le_trans (by exact_mod_cast a1 : (1:ℝ) ≤ a) hx.1
  have xp : 0 < x := by linarith
  have xs : 0 < x+s := by linarith
  rw [windowChar_phase,shiftedWindow,max_eq_right (by linarith),max_eq_right (by linarith),
    ←cisPhase_add,one_mul,shiftedLog,←add_div,Real.log_div xp.ne' pp.ne',Real.log_div xs.ne' pp.ne']
  congr 1
  field_simp [tp.ne',pp.ne',sp.ne'] <;> ring

#print axioms physical_log_mode
#print axioms physical_shifted_mode
end Fleet687.ClassicalPairs
