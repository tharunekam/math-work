import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp

namespace MO474969

open Finset

private def stepFactor (p a k : ℕ) : ℕ :=
  p * ∏ i ∈ (range p).erase (p - a - 1), (a + p * k + 1 + i)

private theorem stepFactor_pos {p a : ℕ} (ha : a < p) (k : ℕ) :
    0 < stepFactor p a k := by
  apply Nat.mul_pos (by omega)
  exact Finset.prod_pos (fun _ _ ↦ by omega)

private theorem stepFactor_mono (p a : ℕ) : Monotone (stepFactor p a) := by
  intro k l hkl
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod
  · intro i hi
    exact Nat.zero_le _
  · intro i hi
    have := Nat.mul_le_mul_left p hkl
    omega

private theorem factorial_step {p a : ℕ} (ha : a < p) (k : ℕ) :
    (a + p * (k + 1)).factorial =
      (a + p * k).factorial * ((k + 1) * stepFactor p a k) := by
  have hmem : p - a - 1 ∈ range p := Finset.mem_range.mpr (by omega)
  have hfactor : a + p * k + 1 + (p - a - 1) = (k + 1) * p := by
    have : a + 1 + (p - a - 1) = p := by omega
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k p]
    omega
  rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.factorial_mul_ascFactorial,
    Nat.ascFactorial_eq_prod_range, ← Finset.mul_prod_erase (range p) _ hmem]
  simp only [hfactor, stepFactor]
  ac_rfl

private noncomputable def ratio (p a b : ℕ) : ℝ :=
  ((a + p * b).factorial : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ))

private theorem ratio_pos (p a b : ℕ) : 0 < ratio p a b := by
  unfold ratio
  exact div_pos (by exact_mod_cast Nat.factorial_pos _)
    (mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _))

theorem factorial_ratio_pos (p a b : ℕ) :
    0 < ((a + p * b).factorial : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ)) :=
  ratio_pos p a b

private theorem ratio_succ {p a : ℕ} (ha : a < p) (k : ℕ) :
    ratio p a (k + 1) = ratio p a k * (stepFactor p a k : ℝ) := by
  unfold ratio
  rw [factorial_step ha, Nat.factorial_succ]
  push_cast
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have ha' : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk' : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

private theorem chord_of_mono_step (f d : ℕ → ℝ) (hf : f 0 = 0)
    (hs : ∀ k, f (k+1) = f k + d k) (hd : Monotone d)
    (m b : ℕ) (hb : b ≤ m) : (m : ℝ) * f b ≤ (b : ℝ) * f m := by
  have cap : ∀ n t : ℕ, n ≤ t → f n ≤ (n : ℝ) * d t := by
    intro n
    induction n with
    | zero => simp [hf]
    | succ n ih =>
      intro t ht
      rw [hs, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih t (by omega)) (hd (by omega))
  induction m, hb using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hs, mul_add]
    exact add_le_add ih (cap b m hm)

theorem factorial_log_chord (p a m b : ℕ) (ha : a < p) (hb : b ≤ m) :
    (m : ℝ) * Real.log (((a + p * b).factorial : ℝ) /
      ((a.factorial : ℝ) * (b.factorial : ℝ))) ≤
    (b : ℝ) * Real.log (((a + p * m).factorial : ℝ) /
      ((a.factorial : ℝ) * (m.factorial : ℝ))) := by
  apply chord_of_mono_step (fun k ↦ Real.log (ratio p a k))
    (fun k ↦ Real.log (stepFactor p a k : ℝ)) _ _ _ m b hb
  · simp [ratio, Nat.factorial_ne_zero]
  · intro k
    rw [ratio_succ ha]
    exact Real.log_mul (ratio_pos p a k).ne' (by exact_mod_cast (stepFactor_pos ha k).ne')
  · intro k l hkl
    apply Real.log_le_log (by exact_mod_cast stepFactor_pos ha k)
    exact_mod_cast stepFactor_mono p a hkl

end MO474969

#print axioms MO474969.factorial_log_chord
