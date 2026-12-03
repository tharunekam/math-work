import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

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

#check MO474969.binomial_first_moment
#check MO474969.weighted_product_le_endpoint_inv
#print axioms MO474969.binomial_first_moment
#print axioms MO474969.weighted_product_le_endpoint
#print axioms MO474969.weighted_product_le_endpoint_inv
