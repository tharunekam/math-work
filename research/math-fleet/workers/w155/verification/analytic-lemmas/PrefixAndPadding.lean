prelude
import Init.Tactics
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic
import Init.Data.Int.Pow
import Init.Data.AC

namespace OMA.A093811Recheck

theorem prefix_weight (weight : Nat → Nat)
    (step : ∀ value, weight value ≤ 9 * weight (value/10))
    (tail value : Nat) : weight value ≤ 9^tail * weight (value / 10^tail) := by
  induction tail generalizing value with
  | zero => simp
  | succ tail ih =>
    calc
      weight value ≤ 9 * weight (value/10) := step value
      _ ≤ 9 * (9^tail * weight ((value/10)/10^tail)) := Nat.mul_le_mul_left 9 (ih _)
      _ = _ := by simp only [Nat.div_div_eq_div_mul, Nat.pow_succ]; ac_rfl

def appendNines : Nat → Nat → Nat
  | 0, v => v
  | e+1, v => appendNines e v * 10 + 9

theorem appendNines_size (e v : Nat) : appendNines e v + 1 = (v+1) * 10^e := by
  induction e with
  | zero => simp [appendNines]
  | succ e ih =>
    calc
      appendNines (e+1) v + 1 = (appendNines e v + 1)*10 := by
        change appendNines e v * 10 + 9 + 1 = (appendNines e v + 1) * 10
        omega
      _ = _ := by rw [ih, Nat.pow_succ, Nat.mul_assoc]

theorem appendNines_weight (weight : Nat → Nat)
    (step : ∀ x, weight (x*10+9) = 9 * weight x)
    (e v : Nat) : weight (appendNines e v) = 9^e * weight v := by
  induction e with
  | zero => simp [appendNines]
  | succ e ih =>
    rw [appendNines, step, ih, Nat.pow_succ]
    ac_rfl

end OMA.A093811Recheck
