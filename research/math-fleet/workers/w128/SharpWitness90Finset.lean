import SharpWitness90
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace FourAP90

/-- Sharpness of the interval-90 upper bound: a four-term-progression-free
40-element set in the same interval and with the canonical progression predicate. -/
theorem sharp_example :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 90 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧ T.card = 40 := by
  refine ⟨points.toFinset, ?_, ?_, (List.toFinset_card_of_nodup points_nodup).trans points_length⟩
  · intro x hx
    exact Finset.mem_Icc.mpr (points_bounds (List.mem_toFinset.mp hx))
  · intro T hsub hT
    obtain ⟨a, d, hc, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < 4) : a + i*d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by decide)
      rw [hs] at hc
      norm_num at hc
    have hit (i : ℕ) (hi : i < 4) : a + i*d ∈ points :=
      List.mem_toFinset.mp (hsub (hmem i hi))
    exact (points_free a d hd ⟨by simpa using hit 0 (by decide), by simpa using hit 1 (by decide),
      hit 2 (by decide), hit 3 (by decide)⟩).elim

end FourAP90
