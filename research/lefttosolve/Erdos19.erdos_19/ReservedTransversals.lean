import DisjointTransversals

open Finset

namespace Erdos19Packing

/-- Reserving additional known lines that also meet both transversals reduces
the available grid by one cell per reserved line. -/
theorem reserved_transversal_cells {n r : ℕ} (U S : Finset (Finset (Fin n)))
    (A B : Finset (Fin n)) (hd : Disjoint A B) (hA : A.card = r) (hB : B.card = r)
    (outside : Disjoint U S)
    (linear : ∀ C ∈ U ∪ S, ∀ D ∈ U ∪ S, C ≠ D → (C ∩ D).card ≤ 1)
    (hitsA : ∀ C ∈ U ∪ S, (A ∩ C).Nonempty)
    (hitsB : ∀ C ∈ U ∪ S, (B ∩ C).Nonempty) :
    U.card + S.card ≤ r * r := by
  classical
  have bound := two_disjoint_transversals (U ∪ S) A B hd linear hitsA hitsB
  simpa only [card_union_of_disjoint outside, hA, hB] using bound

/-- The deficit threshold retains the entire quadratic term r²-r.
For a leader count k, every reserved cell raises its lower bound by one. -/
theorem reserved_leader_lower_bound {n r k : ℕ} (U S : Finset (Finset (Fin n)))
    (A B : Finset (Fin n)) (hd : Disjoint A B) (hA : A.card = r) (hB : B.card = r)
    (outside : Disjoint U S)
    (linear : ∀ C ∈ U ∪ S, ∀ D ∈ U ∪ S, C ≠ D → (C ∩ D).card ≤ 1)
    (hitsA : ∀ C ∈ U ∪ S, (A ∩ C).Nonempty)
    (hitsB : ∀ C ∈ U ∪ S, (B ∩ C).Nonempty)
    (hr : 3 ≤ r) (cutoff : 2 * r * r - r ≤ n) (deficiency : n < U.card + k) :
    r * r - r + S.card < k ∧ 2 * r + S.card < k := by
  have grid := reserved_transversal_cells U S A B hd hA hB outside linear hitsA hitsB
  have floor : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr
  have twice : 2 * r * r = 2 * (r * r) := Nat.mul_assoc _ _ _
  omega

/-- A single reserved transversal line excludes k = 2r+1 as well as k = 2r. -/
theorem one_reserved_leader_lower_bound {n r k : ℕ} (U : Finset (Finset (Fin n)))
    (A B T : Finset (Fin n)) (hd : Disjoint A B) (hA : A.card = r) (hB : B.card = r)
    (fresh : T ∉ U)
    (linear : ∀ C ∈ insert T U, ∀ D ∈ insert T U, C ≠ D → (C ∩ D).card ≤ 1)
    (hitsA : ∀ C ∈ insert T U, (A ∩ C).Nonempty)
    (hitsB : ∀ C ∈ insert T U, (B ∩ C).Nonempty)
    (hr : 3 ≤ r) (cutoff : 2 * r * r - r ≤ n) (deficiency : n < U.card + k) :
    U.card + 1 ≤ r * r ∧ 2 * r + 1 < k := by
  classical
  have grid := two_disjoint_transversals (insert T U) A B hd linear hitsA hitsB
  rw [card_insert_of_notMem fresh, hA, hB] at grid
  have floor : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr
  have twice : 2 * r * r = 2 * (r * r) := Nat.mul_assoc _ _ _
  omega

end Erdos19Packing
