import FormalConjectures.ErdosProblems.«1191»
import FormalConjectures.ErdosProblems.«39»
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A logarithmic density witness for Erdős 1191(ii) gives a witness for Erdős 39

The passage from an ENNReal liminf to an eventual real lower bound follows
Nicholas Wierenga's `positive_liminf_iff` in the registered 1191(ii) reduction R1.
The power estimate below applies to any nonnegative real counting function.
-/

namespace SidonDensity

open Filter Real Set Asymptotics

theorem eventually_power_le {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n) {c : ℝ}
    (hdens : 0 < liminf (fun n : ℕ ↦ ENNReal.ofReal
      (C n / (n : ℝ) ^ (1 / 2 : ℝ) * log n ^ c)) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 2 - ε) ≤ C n := by
  obtain ⟨b, hb, hbl⟩ := exists_between hdens
  have hfin : b ≠ ⊤ := ne_top_of_lt hbl
  have hb' : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hfin
  have hsmall := (isLittleO_log_rpow_rpow_atTop c hε).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_lt_of_lt_liminf hbl, hsmall.bound hb',
    eventually_ge_atTop (1 : ℕ)] with n hn hnlog hn1
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn₀ : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn₁
  have hroot : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn₀ _
  have hεpow : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn₀ _
  have hval := ENNReal.ofReal_pos.mp (hb.trans hn)
  have hlower : b.toReal ≤ C n / (n : ℝ) ^ (1 / 2 : ℝ) * log n ^ c := by
    apply (ENNReal.ofReal_le_ofReal_iff hval.le).1
    simpa only [ENNReal.ofReal_toReal hfin] using hn.le
  change ‖log (n : ℝ) ^ c‖ ≤ b.toReal * ‖(n : ℝ) ^ ε‖ at hnlog
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn₁) _),
    Real.norm_of_nonneg hεpow.le] at hnlog
  have hbound := hlower.trans
    (mul_le_mul_of_nonneg_left hnlog (div_nonneg (hC n) hroot.le))
  have hprod : (n : ℝ) ^ (1 / 2 : ℝ) * b.toReal ≤ (C n * (n : ℝ) ^ ε) * b.toReal := by
    calc
      _ = b.toReal * (n : ℝ) ^ (1 / 2 : ℝ) := mul_comm _ _
      _ ≤ (C n / (n : ℝ) ^ (1 / 2 : ℝ) * (b.toReal * (n : ℝ) ^ ε)) *
          (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hbound hroot.le
      _ = _ := by field_simp [hroot.ne'] <;> ring
  rw [Real.rpow_sub hn₀]
  exact (div_le_iff₀ hεpow).2 ((mul_le_mul_iff_of_pos_right hb').1 hprod)

theorem implies_erdos39 (h : type_of% @Erdos1191.erdos_1191.parts.ii) :
    type_of% @Erdos39.erdos_39 := by
  obtain ⟨A, hInf, hSidon, c, _, hlim⟩ := h
  refine ⟨A, hInf, hSidon, ?_⟩
  intro ε hε
  apply Asymptotics.IsBigO.of_bound 1
  have h := eventually_power_le (C := fun n ↦ ((A ∩ Icc 1 n).ncard : ℝ))
    (by intro n; positivity) hlim hε
  filter_upwards [h] with n hn
  change ‖(n : ℝ) ^ (1 / 2 - ε)‖ ≤ 1 * ‖(((Icc 1 n) ∩ A).ncard : ℝ)‖
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), Set.inter_comm (Icc 1 n) A]
  exact hn

end SidonDensity
