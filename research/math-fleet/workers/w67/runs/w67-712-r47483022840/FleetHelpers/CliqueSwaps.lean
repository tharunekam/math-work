import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! The local replacement count in de Caen's generalization of the Moon–Moser clique inequality.
See D. de Caen, Extension of a theorem of Moon and Moser on complete subgraphs, Ars Combin. 16 (1983). -/

namespace FleetHelpers.CliqueSwaps

open Finset

def Full {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (r : ℕ) (S : Finset V) : Prop :=
  S.powersetCard r ⊆ H

instance {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (r : ℕ) (S : Finset V) :
    Decidable (Full H r S) := by unfold Full; infer_instance

theorem full_mono {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} {T S : Finset V}
    (hTS : T ⊆ S) (full : Full H r S) : Full H r T := by
  intro E he
  obtain ⟨sub,size⟩ := mem_powersetCard.mp he
  exact full (mem_powersetCard.mpr ⟨sub.trans hTS,size⟩)

/-- If x destroys a clique when inserted, at least |S|+1−r distinct one-vertex
swaps also destroy it. A missing edge through x certifies all of those swaps. -/
theorem bad_swaps_lower {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (r : ℕ)
    (S : Finset V) (x : V) (_hx : x ∉ S) (full : Full H r S)
    (bad : ¬ Full H r (insert x S)) :
    S.card + 1-r ≤ (S.filter fun y => ¬ Full H r (insert x (S.erase y))).card := by
  obtain ⟨E,he,miss⟩ : ∃ E ∈ (insert x S).powersetCard r, E ∉ H := by
    by_contra! all
    exact bad all
  obtain ⟨inc,size⟩ := mem_powersetCard.mp he
  have xe : x ∈ E := by
    by_contra h
    apply miss
    apply full
    refine mem_powersetCard.mpr ⟨?_,size⟩
    intro z hz
    exact (mem_insert.mp (inc hz)).resolve_left (fun eq => h (eq ▸ hz))
  have old : E.erase x ⊆ S := by
    intro z hz
    exact (mem_insert.mp (inc (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
  have fails : S \ E.erase x ⊆ S.filter (fun y => ¬ Full H r (insert x (S.erase y))) := by
    intro y hy
    obtain ⟨ys,out⟩ := mem_sdiff.mp hy
    apply mem_filter.mpr
    refine ⟨ys,?_⟩
    intro ok
    apply miss
    apply ok
    refine mem_powersetCard.mpr ⟨?_,size⟩
    intro z hz
    by_cases eq : z = x
    · exact mem_insert.mpr (Or.inl eq)
    · have before := mem_erase.mpr ⟨eq,hz⟩
      exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨fun hzy => out (hzy ▸ before),old before⟩))
  have count := card_le_card fails
  rw [card_sdiff_of_subset old,card_erase_of_mem xe,size] at count
  have hr : 0 < r := size ▸ card_pos.mpr ⟨x,xe⟩
  omega

end FleetHelpers.CliqueSwaps
