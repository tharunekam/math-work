import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

namespace MobiusAlignment

open scoped BigOperators

section Field

variable {K : Type*} [Field K]

/-- Elimination of the intercept and amplitude in the three moment equations. -/
theorem three_moments_iff
    (N S T V Y Z R a b : K)
    (hN : N ≠ 0) (hG : N * T - S ^ 2 ≠ 0) :
    (N * a + b * S = Y ∧ a * S + b * T = Z ∧ a * T + b * V = R) ↔
      a = (Y - ((N * Z - Y * S) / (N * T - S ^ 2)) * S) / N ∧
      b = (N * Z - Y * S) / (N * T - S ^ 2) ∧
      (N * R - Y * T) * (N * T - S ^ 2) =
        (N * Z - Y * S) * (N * V - S * T) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hbG : b * (N * T - S ^ 2) = N * Z - Y * S := by
      linear_combination N * h1 - S * h0
    have hbD : b * (N * V - S * T) = N * R - Y * T := by
      linear_combination N * h2 - T * h0
    have hb : b = (N * Z - Y * S) / (N * T - S ^ 2) :=
      (eq_div_iff hG).2 hbG
    refine ⟨?_, hb, ?_⟩
    · rw [← hb]
      apply (eq_div_iff hN).2
      linear_combination h0
    · linear_combination (N * V - S * T) * hbG - (N * T - S ^ 2) * hbD
  · rintro ⟨ha, hb, hH⟩
    have hbG : b * (N * T - S ^ 2) = N * Z - Y * S :=
      (eq_div_iff hG).1 hb
    have haN : a * N = Y - b * S := by
      rw [hb]
      exact (eq_div_iff hN).1 ha
    have h0 : N * a + b * S = Y := by linear_combination haN
    have hbD : b * (N * V - S * T) = N * R - Y * T := by
      apply mul_right_cancel₀ hG
      calc
        b * (N * V - S * T) * (N * T - S ^ 2) =
            (b * (N * T - S ^ 2)) * (N * V - S * T) := by ring
        _ = (N * Z - Y * S) * (N * V - S * T) := by rw [hbG]
        _ = (N * R - Y * T) * (N * T - S ^ 2) := hH.symm
    refine ⟨h0, ?_, ?_⟩
    · apply mul_left_cancel₀ hN
      linear_combination S * h0 + hbG
    · apply mul_left_cancel₀ hN
      linear_combination T * h0 + hbD

variable {ι : Type*} [Fintype ι]

theorem residual_sum (u y : ι → K) (a b : K) :
    (∑ i, (a + b * u i - y i)) =
      (Fintype.card ι : K) * a + b * (∑ i, u i) - ∑ i, y i := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

theorem residual_first_moment (u y : ι → K) (a b : K) :
    (∑ i, (a + b * u i - y i) * u i) =
      a * (∑ i, u i) + b * (∑ i, u i ^ 2) - ∑ i, y i * u i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem residual_second_moment (u y : ι → K) (a b : K) :
    (∑ i, (a + b * u i - y i) * u i ^ 2) =
      a * (∑ i, u i ^ 2) + b * (∑ i, u i ^ 3) - ∑ i, y i * u i ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem residual_moments_iff (u y : ι → K) (a b : K) :
    ((∑ i, (a + b * u i - y i)) = 0 ∧
      (∑ i, (a + b * u i - y i) * u i) = 0 ∧
      (∑ i, (a + b * u i - y i) * u i ^ 2) = 0) ↔
    ((Fintype.card ι : K) * a + b * (∑ i, u i) = ∑ i, y i) ∧
      (a * (∑ i, u i) + b * (∑ i, u i ^ 2) = ∑ i, y i * u i) ∧
      (a * (∑ i, u i ^ 2) + b * (∑ i, u i ^ 3) = ∑ i, y i * u i ^ 2) := by
  rw [residual_sum, residual_first_moment, residual_second_moment]
  simp only [sub_eq_zero]

theorem residual_moments_iff_eliminated (u y : ι → K) (a b : K)
    (hN : (Fintype.card ι : K) ≠ 0)
    (hG : (Fintype.card ι : K) * (∑ i, u i ^ 2) - (∑ i, u i) ^ 2 ≠ 0) :
    ((∑ i, (a + b * u i - y i)) = 0 ∧
      (∑ i, (a + b * u i - y i) * u i) = 0 ∧
      (∑ i, (a + b * u i - y i) * u i ^ 2) = 0) ↔
      a = ((∑ i, y i) -
        (((Fintype.card ι : K) * (∑ i, y i * u i) - (∑ i, y i) * (∑ i, u i)) /
          ((Fintype.card ι : K) * (∑ i, u i ^ 2) - (∑ i, u i) ^ 2)) * (∑ i, u i)) /
          (Fintype.card ι : K) ∧
      b = ((Fintype.card ι : K) * (∑ i, y i * u i) - (∑ i, y i) * (∑ i, u i)) /
        ((Fintype.card ι : K) * (∑ i, u i ^ 2) - (∑ i, u i) ^ 2) ∧
      ((Fintype.card ι : K) * (∑ i, y i * u i ^ 2) - (∑ i, y i) * (∑ i, u i ^ 2)) *
          ((Fintype.card ι : K) * (∑ i, u i ^ 2) - (∑ i, u i) ^ 2) =
        ((Fintype.card ι : K) * (∑ i, y i * u i) - (∑ i, y i) * (∑ i, u i)) *
          ((Fintype.card ι : K) * (∑ i, u i ^ 3) - (∑ i, u i) * (∑ i, u i ^ 2)) := by
  rw [residual_moments_iff]
  exact three_moments_iff _ _ _ _ _ _ _ _ _ hN hG

end Field

end MobiusAlignment
