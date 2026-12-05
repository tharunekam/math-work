import FleetHelpers.SubsetSampling
import Mathlib.Tactic

namespace FleetHelpers.FifteenUniform
open Finset FleetHelpers.SubsetSampling

/-- The uniform fourteen-colour census gives this single inequality. -/
theorem affine_fourteen (e a : ℕ) (ordinary : e ≤ 220)
    (lower : e ≤ 218 → 2 * e + a ≤ 506)
    (higher : 219 ≤ e → 2 * e + a ≤ 505) :
    13 * e + 6 * a ≤ 3254 := by
  by_cases h : e ≤ 218
  · have h' := lower h
    omega
  · have h' := higher (by omega)
    omega

/-- An incidence bound for ordinary triples and the unordered supports of directions.
The hypothesis applies to each fourteen-colour restriction. -/
theorem fifteen_upper (H P : Finset (Finset (Fin 15)))
    (triples : ∀ e ∈ H, e.card = 3)
    (pairs : ∀ p ∈ P, p.card = 2)
    (localBound : ∀ S : Finset (Fin 15), S.card = 14 →
      13 * (inside H S).card + 6 * (inside P S).card ≤ 3254) :
    2 * H.card + P.card ≤ 625 := by
  classical
  let U := (univ : Finset (Fin 15)).powersetCard 14
  have hH : (∑ S ∈ U, (inside H S).card) = H.card * 12 := by
    have h := incidence H 3 14 (by decide) triples
    have val : (Fintype.card (Fin 15) - 3).choose (14 - 3) = 12 := by
      rw [Fintype.card_fin]
      decide
    simpa only [U, val] using h
  have hP : (∑ S ∈ U, (inside P S).card) = P.card * 13 := by
    have h := incidence P 2 14 (by decide) pairs
    have val : (Fintype.card (Fin 15) - 2).choose (14 - 2) = 13 := by
      rw [Fintype.card_fin]
      decide
    simpa only [U, val] using h
  have countU : U.card = 15 := by
    rw [show U = (univ : Finset (Fin 15)).powersetCard 14 from rfl,
      card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have each (S : Finset (Fin 15)) (mem : S ∈ U) :
      13 * (inside H S).card + 6 * (inside P S).card ≤ 3254 :=
    localBound S (mem_powersetCard.mp mem).2
  have total := sum_le_sum each
  change (∑ S ∈ U, (13 * (inside H S).card + 6 * (inside P S).card)) ≤
    ∑ _S ∈ U, (3254 : ℕ) at total
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hH, hP, sum_const,
    countU, nsmul_eq_mul] at total
  omega

/-- Any local catalogue establishing the two fourteen-colour cases suffices. -/
theorem fifteen_of_cases (H P : Finset (Finset (Fin 15)))
    (triples : ∀ e ∈ H, e.card = 3)
    (pairs : ∀ p ∈ P, p.card = 2)
    (cases : ∀ S : Finset (Fin 15), S.card = 14 →
      (inside H S).card ≤ 220 ∧
      ((inside H S).card ≤ 218 → 2 * (inside H S).card + (inside P S).card ≤ 506) ∧
      (219 ≤ (inside H S).card → 2 * (inside H S).card + (inside P S).card ≤ 505)) :
    2 * H.card + P.card ≤ 625 := by
  apply fifteen_upper H P triples pairs
  intro S hS
  obtain ⟨h0, h1, h2⟩ := cases S hS
  exact affine_fourteen _ _ h0 h1 h2

end FleetHelpers.FifteenUniform
#print axioms FleetHelpers.FifteenUniform.affine_fourteen
#print axioms FleetHelpers.FifteenUniform.fifteen_upper
#print axioms FleetHelpers.FifteenUniform.fifteen_of_cases
