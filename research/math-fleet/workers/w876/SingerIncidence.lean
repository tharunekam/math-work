import Mathlib

/-!
# Window occupancy under all translations of a Singer difference set

For every finite window W, count the points of W whose translate belongs to D.
Every point is counted |D| times over the shifts. In a perfect difference set,
every ordered pair of distinct window points is counted exactly once.
The formula applies to any finite abelian group, in particular a cyclic group.
-/

namespace SingerIncidence

open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def window (D W : Finset G) (t : G) : Finset G :=
  W.filter fun x => x + t ∈ D

/-- Every nonzero additive difference has exactly one ordered representation. -/
def PerfectDifferences (D : Finset G) : Prop :=
  ∀ d : G, d ≠ 0 →
    (univ.filter fun x : G => x ∈ D ∧ d + x ∈ D).card = 1

private theorem point_shifts (D : Finset G) (u : G) :
    (univ.filter fun t : G => u + t ∈ D).card = D.card := by
  have h : (∑ t : G, if u + t ∈ D then (1 : ℕ) else 0) =
      ∑ x : G, if x ∈ D then (1 : ℕ) else 0 :=
    Fintype.sum_equiv (Equiv.addLeft u) _ _ fun _ => rfl
  have hf : (univ.filter fun x : G => x ∈ D) = D := by ext x; simp
  simpa only [Finset.sum_boole, Nat.cast_id, hf] using h

theorem sum_window_card (D W : Finset G) :
    (∑ t : G, (window D W t).card) = W.card * D.card := by
  have h : (∑ t : G, ∑ u ∈ W, if u + t ∈ D then (1 : ℕ) else 0) =
      ∑ u ∈ W, ∑ t : G, if u + t ∈ D then (1 : ℕ) else 0 := Finset.sum_comm
  simpa only [Finset.sum_boole, Nat.cast_id, window, point_shifts, Finset.sum_const,
    Nat.nsmul_eq_mul] using h

theorem pair_shifts (D : Finset G) (hD : PerfectDifferences D) {u v : G}
    (huv : u ≠ v) :
    (univ.filter fun t : G => u + t ∈ D ∧ v + t ∈ D).card = 1 := by
  have h : (∑ t : G, if u + t ∈ D ∧ v + t ∈ D then (1 : ℕ) else 0) =
      ∑ x : G, if x ∈ D ∧ (v - u) + x ∈ D then (1 : ℕ) else 0 := by
    refine Fintype.sum_equiv (Equiv.addLeft u) _ _ ?_
    intro t
    change (if u + t ∈ D ∧ v + t ∈ D then (1 : ℕ) else 0) =
      (if u + t ∈ D ∧ (v - u) + (u + t) ∈ D then (1 : ℕ) else 0)
    rw [show (v - u) + (u + t) = v + t by abel]
  have heq : (univ.filter fun t : G => u + t ∈ D ∧ v + t ∈ D).card =
      (univ.filter fun x : G => x ∈ D ∧ (v - u) + x ∈ D).card := by
    simpa only [Finset.sum_boole, Nat.cast_id] using h
  exact heq.trans (hD (v - u) (sub_ne_zero.mpr huv.symm))

theorem sum_window_ordered_pairs (D W : Finset G) (hD : PerfectDifferences D) :
    (∑ t : G, (window D W t).card * ((window D W t).card - 1)) =
      W.card * (W.card - 1) := by
  have hrow (t : G) : (window D W t).offDiag =
      W.offDiag.filter (fun p => p.1 + t ∈ D ∧ p.2 + t ∈ D) := by
    ext p
    simp only [window, Finset.mem_offDiag, Finset.mem_filter]
    tauto
  have hexchange :
      (∑ t : G, ∑ p ∈ W.offDiag,
        if p.1 + t ∈ D ∧ p.2 + t ∈ D then (1 : ℕ) else 0) =
      ∑ p ∈ W.offDiag, ∑ t : G,
        if p.1 + t ∈ D ∧ p.2 + t ∈ D then (1 : ℕ) else 0 := Finset.sum_comm
  calc
    _ = ∑ t : G, (window D W t).offDiag.card := by
      simp only [Finset.offDiag_card, Nat.mul_sub_one]
    _ = ∑ p ∈ W.offDiag, (univ.filter fun t : G => p.1 + t ∈ D ∧ p.2 + t ∈ D).card := by
      simpa only [Finset.sum_boole, Nat.cast_id, ← hrow] using hexchange
    _ = ∑ _p ∈ W.offDiag, 1 := by
      exact Finset.sum_congr rfl fun p hp => pair_shifts D hD (Finset.mem_offDiag.mp hp).2.2
    _ = _ := by simp [Nat.mul_sub_one]

end SingerIncidence
