/-
SPDX-License-Identifier: Apache-2.0

The exact ordinal-arithmetic reduction needed by the Galvin--Larson
limit construction. It uses the already checked expansion of finite CNF
coefficients into a descending list of powers of omega. No Ramsey
theorem or countability assumption is used in the arithmetic theorem.
-/

import W19ThreeSummands
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace W19DecomposableLimit

open Cardinal Ordinal Order W19ThreeSummands

universe u

/-- The last expanded CNF summand of a nonprincipal limit ordinal is an
infinite power of omega; the preceding sum is at least as large. -/
theorem exists_decomposition_of_nonprincipal_limit (β : Ordinal.{u})
    (hnp : ¬ IsPrincipal (· + ·) β) (hlim : IsSuccLimit β) :
    ∃ ρ σ : Ordinal.{u}, ω ≤ σ ∧ σ ≤ ρ ∧ ρ < β ∧ σ < β ∧ β = ρ + σ := by
  have hsum := expandedExponents_sum β
  have hsort := expandedExponents_sorted β
  rcases List.eq_nil_or_concat' (expandedExponents β) with hnil | ⟨t, a, ht⟩
  · have hβ : β = 0 := by simpa only [hnil, List.map_nil, List.sum_nil] using hsum.symm
    subst β
    exact (hnp Ordinal.isPrincipal_zero).elim
  · let ρ : Ordinal.{u} := (t.map (fun e => (ω : Ordinal.{u}) ^ e)).sum
    let σ : Ordinal.{u} := ω ^ a
    have hβ : β = ρ + σ := by
      rw [ht] at hsum
      simpa only [ρ, σ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hsum.symm
    have htne : t ≠ [] := by
      intro hempty
      have heq : β = ω ^ a := by simpa [ρ, σ, hempty] using hβ
      apply hnp
      rw [heq]
      exact Ordinal.isPrincipal_add_omega0_opow a
    have ha : a ≠ 0 := by
      intro hazero
      have hsucc : β = ρ + 1 := by simpa only [σ, hazero, Ordinal.opow_zero] using hβ
      exact hlim.succ_ne ρ (by simpa only [Order.succ_eq_add_one] using hsucc.symm)
    have hω : (ω : Ordinal.{u}) ≤ σ := by
      change (ω : Ordinal.{u}) ≤ ω ^ a
      calc
        (ω : Ordinal.{u}) = ω ^ (1 : Ordinal.{u}) := (Ordinal.opow_one _).symm
        _ ≤ ω ^ a := Ordinal.opow_le_opow_right Ordinal.omega0_pos
          (one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ha))
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil t htne
    rw [ht] at hsort
    have hab : a ≤ b := (List.pairwise_append.mp hsort).2.2 b hb a (by simp)
    have hσρ : σ ≤ ρ :=
      (Ordinal.opow_le_opow_right Ordinal.omega0_pos hab).trans
        (List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩))
    have hρβ : ρ < β := by
      rw [hβ]
      exact lt_add_of_pos_right ρ (Ordinal.omega0_pos.trans_le hω)
    exact ⟨ρ, σ, hω, hσρ, hρβ, hσρ.trans_lt hρβ, hβ⟩

/-- Countability of both pieces is transported from their strict ordinal
bounds, rather than assumed after the decomposition. -/
theorem countable_decomposition_of_nonprincipal_limit (β : Ordinal.{u})
    (hβ : β.card ≤ ℵ₀) (hnp : ¬ IsPrincipal (· + ·) β) (hlim : IsSuccLimit β) :
    ∃ ρ σ : Ordinal.{u}, ρ.card ≤ ℵ₀ ∧ σ.card ≤ ℵ₀ ∧
      ω ≤ σ ∧ σ ≤ ρ ∧ β = ρ + σ := by
  obtain ⟨ρ, σ, hω, hσρ, hρβ, hσβ, heq⟩ :=
    exists_decomposition_of_nonprincipal_limit β hnp hlim
  exact ⟨ρ, σ, (Ordinal.card_le_card hρβ.le).trans hβ,
    (Ordinal.card_le_card hσβ.le).trans hβ, hω, hσρ, heq⟩

end W19DecomposableLimit
