import ProjectionSweepCut
import ProjectionSweepPacking

namespace Erdos132.ProjectionSweepCut

open Finset
open Erdos132.ProjectionSweep (prefixMass prefixMass_zero prefixMass_succ mass_le_event_count)
open scoped Classical

theorem leftSites_card {n : ℕ} {α : Type*} (P : Fin n ≃ α) {m : ℕ} (inside : m < n) :
    (leftSites P m).card=m := by
  let cut : Fin n := ⟨m,inside⟩
  have identify : (univ : Finset (Fin n)).filter (fun i => i.val < m) = Iio cut := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_Iio]
    rfl
  simpa only [leftSites,card_map,identify] using (Fin.card_Iio cut)

theorem exits_triangle {n : ℕ} {α : Type*} (P Q R : Fin n ≃ α) (m : ℕ) :
    (exits P R m).card ≤ (exits P Q m).card+(exits Q R m).card := by
  classical
  have sub : exits P R m ⊆ exits P Q m ∪ exits Q R m := by
    intro x hx
    have info := mem_sdiff.mp hx
    by_cases center : x∈leftSites Q m
    · exact mem_union_right _ (mem_sdiff.mpr ⟨center,info.2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨info.1,center⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

noncomputable def transition {n : ℕ} {α : Type*} (P : ℕ → Fin n ≃ α) (m k : ℕ) : ℕ :=
  (exits (P k) (P (k+1)) m).card

/-- When the endpoint cuts are disjoint, summing exits over every intermediate
move accounts for the entire starting half. -/
theorem cut_mass {n : ℕ} {α : Type*} (P : ℕ → Fin n ≃ α) {m : ℕ} (inside : m < n) (D : ℕ)
    (opposite : Disjoint (leftSites (P 0) m) (leftSites (P D) m)) :
    m ≤ prefixMass (transition P m) D := by
  classical
  have bound (k : ℕ) : (exits (P 0) (P k) m).card ≤ prefixMass (transition P m) k := by
    induction k with
    | zero => simp [exits,prefixMass_zero,prefixMass_succ]
    | succ k ih =>
      have next := exits_triangle (P 0) (P k) (P (k+1)) m
      rw [prefixMass_succ]
      exact next.trans (Nat.add_le_add_right ih _)
  have all : exits (P 0) (P D) m=leftSites (P 0) m := by
    ext x
    constructor
    · intro h
      exact (mem_sdiff.mp h).1
    · intro hx
      exact mem_sdiff.mpr ⟨hx,fun hy => disjoint_left.mp opposite hx hy⟩
  have total := bound D
  rw [all,leftSites_card _ inside] at total
  exact total

/-- Finite ordered-trace reduction of the half-linear direction bound. The
local inputs concern only the depth at one event and the distance between
two event indices with a genuine central crossing. -/
theorem half_le_events {n : ℕ} {α : Type*} (P : ℕ → Fin n ≃ α) {m : ℕ}
    (inside : m < n) (D : ℕ)
    (opposite : Disjoint (leftSites (P 0) m) (leftSites (P D) m))
    (single : ∀ i, i < D → transition P m i ≤ D)
    (apart : ∀ i j, i < j → j < D → 0 < transition P m i → 0 < transition P m j →
       transition P m i+transition P m j ≤ j-i) : m ≤ D :=
  (cut_mass P inside D opposite).trans (mass_le_event_count D (transition P m) single apart)

end Erdos132.ProjectionSweepCut

#print axioms Erdos132.ProjectionSweepCut.exits_triangle
#print axioms Erdos132.ProjectionSweepCut.cut_mass
#print axioms Erdos132.ProjectionSweepCut.half_le_events
