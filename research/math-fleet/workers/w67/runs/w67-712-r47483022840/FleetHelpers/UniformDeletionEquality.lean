import FleetHelpers.SubsetSampling
import Mathlib.Tactic

namespace FleetHelpers.UniformDeletionEquality
open Finset FleetHelpers.SubsetSampling

/-- Sum the ordinary-triple and repeated-pair contribution of every one-colour deletion. -/
theorem score_bound {n : ℕ} (hn : 4 ≤ n) (H P : Finset (Finset (Fin n)))
    (triples : ∀ e ∈ H, e.card = 3) (pairs : ∀ p ∈ P, p.card = 2) (cap : ℕ)
    (bound : ∀ S : Finset (Fin n), S.card = n - 1 →
      2 * (inside H S).card + (inside P S).card ≤ cap) :
    2 * (H.card * (n - 3)) + P.card * (n - 2) ≤ n * cap := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard (n - 1)
  have weight (k : ℕ) (hk : k < n) :
      (Fintype.card (Fin n) - k).choose (n - 1 - k) = n - k := by
    rw [Fintype.card_fin]
    let m := n - k - 1
    have h₁ : n - k = m + 1 := by dsimp [m]; omega
    have h₂ : n - 1 - k = m := by dsimp [m]; omega
    rw [h₂, h₁, Nat.choose_succ_self_right]
  have tripleSum : (∑ S ∈ U, (inside H S).card) = H.card * (n - 3) := by
    simpa only [U, weight 3 (by omega)] using incidence H 3 (n - 1) (by omega) triples
  have pairSum : (∑ S ∈ U, (inside P S).card) = P.card * (n - 2) := by
    simpa only [U, weight 2 (by omega)] using incidence P 2 (n - 1) (by omega) pairs
  have size : U.card = n := by
    change ((univ : Finset (Fin n)).powersetCard (n - 1)).card = n
    rw [card_powersetCard, card_univ]
    simpa only [Nat.sub_zero, Fintype.card_fin] using weight 0 (by omega)
  have row (S : Finset (Fin n)) (mem : S ∈ U) := bound S (mem_powersetCard.mp mem).2
  have total := sum_le_sum row
  change (∑ S ∈ U, (2 * (inside H S).card + (inside P S).card)) ≤ ∑ _S ∈ U, cap at total
  rw [sum_add_distrib, ← mul_sum, tripleSum, pairSum, sum_const, size, nsmul_eq_mul] at total
  exact total

theorem fifteen_equality (H P : Finset (Finset (Fin 15)))
    (triples : ∀ e ∈ H, e.card = 3) (pairs : ∀ p ∈ P, p.card = 2)
    (localCap : ∀ S : Finset (Fin 15), S.card = 14 →
      2 * (inside H S).card + (inside P S).card ≤ 505)
    (ordinary : H.card ≤ 275) (equality : 2 * H.card + P.card = 625) :
    H.card = 275 ∧ P.card = 75 := by
  have total := score_bound (n := 15) (by decide) H P triples pairs 505 localCap
  omega

theorem fifteen_below (H P : Finset (Finset (Fin 15)))
    (triples : ∀ e ∈ H, e.card = 3) (pairs : ∀ p ∈ P, p.card = 2)
    (localCap : ∀ S : Finset (Fin 15), S.card = 14 →
      2 * (inside H S).card + (inside P S).card ≤ 505)
    (ordinary : H.card ≤ 274) : 2 * H.card + P.card ≤ 624 := by
  have total := score_bound (n := 15) (by decide) H P triples pairs 505 localCap
  omega

theorem sixteen_residual (H P : Finset (Finset (Fin 16)))
    (triples : ∀ e ∈ H, e.card = 3) (pairs : ∀ p ∈ P, p.card = 2)
    (localCap : ∀ S : Finset (Fin 16), S.card = 15 →
      2 * (inside H S).card + (inside P S).card ≤ 624)
    (ordinary : H.card = 334) : 2 * H.card + P.card ≤ 760 := by
  have total := score_bound (n := 16) (by decide) H P triples pairs 624 localCap
  omega

end FleetHelpers.UniformDeletionEquality
#print axioms FleetHelpers.UniformDeletionEquality.score_bound
#print axioms FleetHelpers.UniformDeletionEquality.fifteen_equality
#print axioms FleetHelpers.UniformDeletionEquality.fifteen_below
#print axioms FleetHelpers.UniformDeletionEquality.sixteen_residual
