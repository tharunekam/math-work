import Mathlib

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace Erdos19Packing.MatchingCoverExample

open Finset

abbrev Support := Finset (Fin 8)

def first : Support := {0, 1, 2}
def second : Support := {3, 4, 5}
def third : Support := {0, 3, 6}
def heavy : Finset Support := {first, second, third}
def pairs : Finset Support :=
  {{0,4}, {0,5}, {1,3}, {1,4}, {1,5}, {2,3}, {2,4}, {2,5}, {0,7}, {3,7}}

def missed (A : Support) : Finset Support := pairs.filter fun e => Disjoint e A
def kept (chosen : Finset Support) : Finset Support :=
  pairs.filter fun e => ∀ A ∈ chosen, (e ∩ A).Nonempty
def IsMatching (S : Finset Support) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint e f

/-- Every proposed support has the correct rank, and the 13 distinct supports
meet in at most one clique index pairwise. -/
theorem linear_family :
    pairs.card = 10 ∧ heavy.card = 3 ∧ (pairs ∪ heavy).card = 13 ∧
    (∀ e ∈ pairs, e.card = 2) ∧ (∀ A ∈ heavy, A.card = 3) ∧
    ∀ A ∈ pairs ∪ heavy, ∀ D ∈ pairs ∪ heavy, A ≠ D → (A ∩ D).card ≤ 1 := by
  decide +kernel

/-- Exactly eight pairs meet both selected heavy supports. Each heavy support by
itself meets nine, and misses a single pair. -/
theorem selected_pair :
    ({first, second} : Finset Support) ⊆ heavy ∧
    missed first = {{3,7}} ∧ missed second = {{0,7}} ∧
    (kept {first}).card = 9 ∧ (kept {second}).card = 9 ∧
    (kept {first, second}).card = 8 := by
  decide +kernel

/-- These incidence data satisfy the simultaneous matching-cover criterion. -/
theorem simultaneous_cover :
    ∃ D ⊆ heavy, (∀ A ∈ D, IsMatching (missed A)) ∧ (kept D).card ≤ 8 := by
  refine ⟨{first, second},selected_pair.1,?_,selected_pair.2.2.2.2.2.le⟩
  intro A hA
  simp only [mem_insert,mem_singleton] at hA
  rcases hA with rfl | rfl
  · rw [selected_pair.2.1]
    intro e he f hf ne
    exact (ne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim
  · rw [selected_pair.2.2.1]
    intro e he f hf ne
    exact (ne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim

/-- The pair count exceeds eight, and no heavy support meets every pair. -/
theorem outside_pair_and_transversal_criteria :
    8 < pairs.card ∧ ∀ A ∈ heavy, (missed A).Nonempty := by
  decide +kernel

/-- No single selected support works, even allowing eight residual pairs.
The third heavy support misses two pairs that meet at index one. -/
theorem no_single_cover (A : Support) (inH : A ∈ heavy) :
    ¬ (IsMatching (missed A) ∧ (kept {A}).card ≤ 8) := by
  intro h
  simp only [heavy, mem_insert, mem_singleton] at inH
  rcases inH with rfl | rfl | rfl
  · have bound := h.2
    rw [selected_pair.2.2.2.1] at bound
    omega
  · have bound := h.2
    rw [selected_pair.2.2.2.2.1] at bound
    omega
  · have clash := h.1 {1,4} (by decide +kernel) {1,5} (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : ¬ Disjoint ({1,4} : Support) {1,5}) clash

/-- To realize this support family with eight cliques of order eight, assign
one shared vertex to each support and fill each remaining place with a
private vertex. The 13 shared vertices need 35 private vertices. -/
theorem clique_padding :
    (∀ i : Fin 8, ((pairs ∪ heavy).filter fun A => i ∈ A).card ≤ 8) ∧
    (∑ i : Fin 8, (8 - ((pairs ∪ heavy).filter fun A => i ∈ A).card)) = 35 := by
  decide +kernel

end Erdos19Packing.MatchingCoverExample
