import FleetHelpers.CliqueSwaps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Count the successful and failed one-vertex extensions of full sets. -/

namespace FleetHelpers.CliqueDegrees

open Finset FleetHelpers.CliqueSwaps

variable {V : Type*} [Fintype V] [DecidableEq V]

def cliques (H : Finset (Finset V)) (r s : ℕ) : Finset (Finset V) :=
  univ.powersetCard s |>.filter (Full H r)

theorem mem_cliques {H : Finset (Finset V)} {r s : ℕ} {S : Finset V} :
    S ∈ cliques H r s ↔ S.card=s ∧ Full H r S := by
  simp [cliques,mem_powersetCard]

def yes (H : Finset (Finset V)) (r : ℕ) (S : Finset V) : Finset V :=
  Sᶜ.filter fun x => Full H r (insert x S)

def no (H : Finset (Finset V)) (r : ℕ) (S : Finset V) : Finset V :=
  Sᶜ.filter fun x => ¬ Full H r (insert x S)

theorem degree_partition (H : Finset (Finset V)) (r : ℕ) (S : Finset V) :
    (yes H r S).card + (no H r S).card = Fintype.card V - S.card := by
  simpa only [yes,no,card_compl] using Sᶜ.card_filter_add_card_filter_not (fun x => Full H r (insert x S))

theorem failed_extension_sum (H : Finset (Finset V)) (r : ℕ) (S : Finset V) (full : Full H r S) :
    (S.card+1-r)*(no H r S).card ≤ ∑ y ∈ S, (no H r (S.erase y)).card := by
  have localBound (x : V) (hx : x ∈ no H r S) :
      S.card+1-r ≤ ∑ y ∈ S, if x ∈ no H r (S.erase y) then 1 else 0 := by
    obtain ⟨hout,hbad⟩ := mem_filter.mp hx
    have absent := mem_compl.mp hout
    have eq : S.filter (fun y => ¬ Full H r (insert x (S.erase y))) =
        S.filter (fun y => x ∈ no H r (S.erase y)) := by
      apply filter_congr
      intro y _
      have erased : x ∉ S.erase y := fun hy => absent (mem_erase.mp hy).2
      simp [no,erased]
    rw [← card_filter,← eq]
    exact bad_swaps_lower H r S x absent full hbad
  calc
    _ = ∑ _x ∈ no H r S, (S.card+1-r) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ no H r S, ∑ y ∈ S, if x ∈ no H r (S.erase y) then 1 else 0 :=
      sum_le_sum localBound
    _ = ∑ y ∈ S, ∑ x ∈ no H r S, if x ∈ no H r (S.erase y) then 1 else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      rw [← card_filter]
      exact card_le_card (fun x hx => (mem_filter.mp hx).2)

end FleetHelpers.CliqueDegrees
