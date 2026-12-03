import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1_H3_R1
open Real
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∀ p : ℕ, 3 ≤ p → p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    (E.card : ℝ) ≤ (p : ℝ) * exp (-(1 / 2 : ℝ) * log (log (p : ℝ)) ^ ((1 : ℝ) + 1))

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1_H3_R1


namespace W01E142

def E31 : Finset (ZMod 31) := Finset.univ.erase 0

theorem card_E31 : E31.card = 30 := by decide +kernel

theorem noAP31 : ¬ ∃ a d : ZMod 31, d ≠ 0 ∧
    ∀ i : ℕ, i < 31 → a + (i : ZMod 31) * d ∈ E31 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  rintro ⟨a, d, hd, h⟩
  let t : ZMod 31 := -a / d
  have hzero : a + (t.val : ZMod 31) * d = 0 := by
    rw [ZMod.natCast_zmod_val]
    change a + (-a / d) * d = 0
    rw [div_mul_cancel₀ _ hd, add_neg_cancel]
  have hmem := h t.val (ZMod.val_lt t)
  rw [hzero] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

end W01E142

namespace W01E142

theorem real_bound :
    (31 : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.log (Real.log (31 : ℝ)) ^ ((1 : ℝ) + 1)) < 30 := by
  have hcube : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_nonneg 1) (by decide)
  have heq : Real.exp 3 = (Real.exp 1) ^ 3 := by
    simpa using Real.exp_nat_mul 1 3
  have hlog : 3 < Real.log 31 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 31)).2
    rw [heq]
    calc
      (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := hcube
      _ < 31 := by norm_num
  have hloglog : 1 < Real.log (Real.log 31) :=
    (Real.lt_log_iff_exp_lt (by linarith : 0 < Real.log 31)).2
      (Real.exp_one_lt_three.trans hlog)
  have hsquare : 1 < (Real.log (Real.log 31)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (Real.log 31) - 1)]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, neg_mul, Real.exp_neg,
    ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * (Real.log (Real.log 31)) ^ 2)]

end W01E142

theorem OMA.disproof : ¬ (OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1_H3_R1.H2) := by
  intro h
  have hbound := h 31 (by decide) 31 (by decide) (by decide)
    W01E142.E31 W01E142.noAP31
  rw [W01E142.card_E31] at hbound
  exact (not_le_of_gt W01E142.real_bound) hbound
#print axioms OMA.disproof
