import FormalConjectures.ErdosProblems.«32»
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A bridge from discrete to real logarithmic counting bounds

This support lemma converts the exact discrete hypothesis into the pinned
Formal Conjectures logarithmic-bound statement. It proves an implication only.
-/

open Filter Asymptotics
open scoped Classical

namespace W22Bridge

/-- The discrete logarithmic counting bound supplies the real logarithmic bound. -/
theorem log_bound_of_discrete
    (h : ∃ (A : Set ℕ) (C N₀ : ℕ), 1 ≤ C ∧
      (∀ n : ℕ, N₀ ≤ n → ∃ p : ℕ, p.Prime ∧ ∃ a ∈ A, n = p + a) ∧
      ∀ N : ℕ, N₀ ≤ N →
        ((Finset.Icc 1 N).filter (fun a => a ∈ A)).card ≤ C * Nat.log 2 N) :
    type_of% @Erdos32.erdos_32.variants.log_bound := by
  obtain ⟨A, C, N₀, _, hcover, hcard⟩ := h
  refine ⟨A, Filter.eventually_atTop.mpr ⟨N₀, hcover⟩, ?_⟩
  apply Asymptotics.IsBigO.of_bound ((C : ℝ) / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.log_natCast_nonneg N)]
  have hcount :
      (((Finset.Icc 1 N).filter (fun a => a ∈ A)).card : ℝ) ≤
        (C : ℝ) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast hcard N hN
  calc
    (((Finset.Icc 1 N).filter (fun a => a ∈ A)).card : ℝ)
        ≤ (C : ℝ) * (Nat.log 2 N : ℝ) := hcount
    _ ≤ (C : ℝ) * Real.logb 2 N :=
      mul_le_mul_of_nonneg_left (Real.natLog_le_logb N 2) (Nat.cast_nonneg C)
    _ = ((C : ℝ) / Real.log 2) * Real.log N := by
      rw [Real.logb]
      ring

end W22Bridge

#print axioms W22Bridge.log_bound_of_discrete
