import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace SunDenseMenu
open Finset

/-- A maximal collection of nonconflicting witnesses covers all witnesses by conflict.
The relation includes equality, so selected witnesses cover themselves. -/
theorem independent_cover {α : Type*} (conflict : α → α → Prop)
    (self : ∀ x, conflict x x) (sym : ∀ {x y}, conflict x y → conflict y x)
    (s : Finset α) :
    ∃ m : Finset α, m ⊆ s ∧
      (∀ x ∈ m, ∀ y ∈ m, x ≠ y → ¬ conflict x y) ∧
      (∀ x ∈ s, ∃ y ∈ m, conflict x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨m, sub, free, covers⟩ := ih
    by_cases hit : ∃ y ∈ m, conflict x y
    · refine ⟨m, sub.trans (subset_insert _ _), free, ?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hit
      · exact covers z hz
    · refine ⟨insert x m, insert_subset_insert _ sub, ?_, ?_⟩
      · intro y hy z hz ne h
        rcases mem_insert.mp hy with rfl | hy
        · rcases mem_insert.mp hz with rfl | hz
          · exact ne rfl
          · exact hit ⟨z, hz, h⟩
        · rcases mem_insert.mp hz with rfl | hz
          · exact hit ⟨y, hy, sym h⟩
          · exact free y hy z hz ne h
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact ⟨_, mem_insert_self _ _, self _⟩
        · obtain ⟨y, hy, H⟩ := covers z hz
          exact ⟨y, mem_insert_of_mem hy, H⟩

def neighbors {α : Type*} (s : Finset α) (conflict : α → α → Prop) [DecidableRel conflict]
    (x : α) : Finset α := s.filter fun y => conflict y x

/-- An integer bound that survives arbitrary deletion of vertices. For the Sun application
the vertices are retained prime/index triples. Two distinct triples conflict only within a
common output integer, when they share an index or prime. -/
theorem pack_by_conflicts {α : Type*} (s : Finset α) (conflict : α → α → Prop)
    [DecidableRel conflict] (self : ∀ x, conflict x x)
    (sym : ∀ {x y}, conflict x y → conflict y x) (D : ℕ) :
    ∃ m : Finset α, m ⊆ s ∧ (∀ x ∈ m, ∀ y ∈ m, x ≠ y → ¬ conflict x y) ∧
      s.card*D ≤ (∑ x ∈ s, (neighbors s conflict x).card) + m.card*D^2 := by
  classical
  let N := neighbors s conflict
  let low := s.filter fun x => (N x).card ≤ D
  let high := s.filter fun x => ¬ (N x).card ≤ D
  obtain ⟨m, sub, free, cover⟩ := independent_cover conflict self sym low
  refine ⟨m, sub.trans (filter_subset _ _), free, ?_⟩
  have incl : low ⊆ m.biUnion N := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := cover x hx
    exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨(mem_filter.mp hx).1, hxy⟩⟩
  have boundLow : low.card ≤ m.card*D :=
    (card_le_card incl).trans (card_biUnion_le_card_mul m N D fun y hy => (mem_filter.mp (sub hy)).2)
  have boundHigh : high.card*D ≤ ∑ x ∈ s, (N x).card := by
    calc
      high.card*D = ∑ _x ∈ high, D := by simp
      _ ≤ ∑ x ∈ high, (N x).card := by
        apply sum_le_sum
        intro x hx
        exact (lt_of_not_ge (mem_filter.mp hx).2).le
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have parts : low.card + high.card = s.card :=
    card_filter_add_card_filter_not (fun x => (N x).card ≤ D)
  change s.card*D ≤ (∑ x ∈ s, (N x).card) + m.card*D^2
  calc
    s.card*D = high.card*D + low.card*D := by rw [← parts]; ring
    _ ≤ (∑ x ∈ s, (N x).card) + (m.card*D)*D :=
      Nat.add_le_add boundHigh (Nat.mul_le_mul_right D boundLow)
    _ = _ := by ring

#print axioms independent_cover
#print axioms pack_by_conflicts
end SunDenseMenu
