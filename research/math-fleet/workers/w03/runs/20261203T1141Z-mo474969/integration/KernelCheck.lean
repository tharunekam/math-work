import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
Exact factorial inequality asked by Pablo Spiga on MathOverflow, July 13, 2024.
Source: https://mathoverflow.net/questions/474969/inequality-involving-factorials
Prepared in the tharunekam w03 research lane. Standalone kernel verification
does not establish Left to Solve catalog admission or upstream acceptance.
-/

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

namespace MO474969

open scoped BigOperators

/-- The first moment of the binomial weights. The zero term can be omitted. -/
theorem binomial_first_moment (m : ℕ) (q : ℝ) :
    (∑ b ∈ Finset.Icc 1 m,
      (m.choose b : ℝ) * q ^ b * (1 - q) ^ (m - b) * (b : ℝ)) = (m : ℝ) * q := by
  cases m with
  | zero => simp
  | succ n =>
    have hset : Finset.Icc 1 (n + 1) = Finset.Ico 1 ((n + 1) + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
    rw [hset, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    calc
      _ = ∑ k ∈ Finset.range (n + 1), ((n + 1 : ℕ) : ℝ) * q *
          (q ^ k * (1 - q) ^ (n - k) * (n.choose k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k _
        have hc : (n + 1).choose (k + 1) * ((k + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * n.choose k := by
          exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
        rw [Nat.add_sub_add_right, pow_succ]
        linear_combination (q ^ k * q * (1 - q) ^ (n - k)) * hc
      _ = _ := by
        rw [← Finset.mul_sum, ← add_pow, add_sub_cancel, one_pow, mul_one]

/-- An endpoint bound on logarithms controls the binomially weighted product. -/
theorem weighted_product_le_endpoint (m : ℕ) (hm : 0 < m) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : ℕ → ℝ) (hf : ∀ b, 0 < f b)
    (hchord : ∀ b ≤ m, (m : ℝ) * Real.log (f b) ≤ (b : ℝ) * Real.log (f m)) :
    (∏ b ∈ Finset.Icc 1 m,
      (f b) ^ ((m.choose b : ℝ) * q ^ b * (1 - q) ^ (m - b))) ≤ (f m) ^ q := by
  let w (b : ℕ) : ℝ := (m.choose b : ℝ) * q ^ b * (1 - q) ^ (m - b)
  have hw (b : ℕ) : 0 ≤ w b := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
      (pow_nonneg (sub_nonneg.mpr hq1) _)
  change (∏ b ∈ Finset.Icc 1 m, (f b) ^ w b) ≤ (f m) ^ q
  apply (Real.log_le_log_iff (Finset.prod_pos (fun b _ => Real.rpow_pos_of_pos (hf b) _))
    (Real.rpow_pos_of_pos (hf m) _)).mp
  rw [Real.log_prod (fun b _ => (Real.rpow_pos_of_pos (hf b) _).ne'), Real.log_rpow (hf m)]
  simp_rw [Real.log_rpow (hf _)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply (mul_le_mul_iff_of_pos_left hm').mp
  calc
    (m : ℝ) * (∑ b ∈ Finset.Icc 1 m, w b * Real.log (f b))
        = ∑ b ∈ Finset.Icc 1 m, w b * ((m : ℝ) * Real.log (f b)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun b _ => by ring)
    _ ≤ ∑ b ∈ Finset.Icc 1 m, w b * ((b : ℝ) * Real.log (f m)) := by
          apply Finset.sum_le_sum
          intro b hb
          exact mul_le_mul_of_nonneg_left (hchord b (Finset.mem_Icc.mp hb).2) (hw b)
    _ = (∑ b ∈ Finset.Icc 1 m, w b * (b : ℝ)) * Real.log (f m) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun b _ => by ring)
    _ = _ := by
          rw [show (∑ b ∈ Finset.Icc 1 m, w b * (b : ℝ)) = (m : ℝ) * q from
            binomial_first_moment m q]
          ring

theorem weighted_product_le_endpoint_inv (m p : ℕ) (hp : 2 ≤ p) (hpm : p ≤ m)
    (f : ℕ → ℝ) (hf : ∀ b, 0 < f b)
    (hchord : ∀ b ≤ m, (m : ℝ) * Real.log (f b) ≤ (b : ℝ) * Real.log (f m)) :
    (∏ b ∈ Finset.Icc 1 m,
      (f b) ^ ((m.choose b : ℝ) * (1 / (p : ℝ)) ^ b *
        (1 - 1 / (p : ℝ)) ^ (m - b))) ≤ (f m) ^ (1 / (p : ℝ)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  exact weighted_product_le_endpoint m (by omega) _ (by positivity)
    ((div_le_one (lt_of_lt_of_le zero_lt_one hp')).mpr hp') f hf hchord

end MO474969

theorem MO474969.factorial_binomial_inequality : ∀ p a₀ a₁ : ℕ, 2 ≤ p → a₀ ≤ p - 1 → p ≤ a₁ →
    (∏ b ∈ Finset.Icc 1 a₁,
      (((a₀ + b * p).factorial : ℝ) /
        ((a₀.factorial : ℝ) * (b.factorial : ℝ))) ^
      ((a₁.choose b : ℝ) * (1 / (p : ℝ) ^ b) *
        (1 - 1 / (p : ℝ)) ^ (a₁ - b))) ≤
    (((a₀ + a₁ * p).factorial : ℝ) /
      ((a₀.factorial : ℝ) * (a₁.factorial : ℝ))) ^ (1 / (p : ℝ)) := by
  intro p a₀ a₁ hp ha hpm
  have ha' : a₀ < p := by omega
  simpa only [div_pow, one_pow, Nat.mul_comm] using
    MO474969.weighted_product_le_endpoint_inv a₁ p hp hpm
      (fun b ↦ ((a₀ + p * b).factorial : ℝ) /
        ((a₀.factorial : ℝ) * (b.factorial : ℝ)))
      (MO474969.factorial_ratio_pos p a₀)
      (fun b hb ↦ MO474969.factorial_log_chord p a₀ a₁ b ha' hb)

#print axioms MO474969.factorial_binomial_inequality
#check MO474969.factorial_binomial_inequality
