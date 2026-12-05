import NewNeighbors
import PathExclusion
import Mathlib

namespace W141

open SimpleGraph

/-- Numerical names for the previously encountered neighbors of a vertex. -/
def oldNeighborIds {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) : Finset ℕ :=
  (Finset.range xs.length).filter (fun i => G.Adj c (named xs fallback i))

theorem oldNeighborIds_spec {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) (i : ℕ) :
    i ∈ oldNeighborIds G xs fallback c ↔ i < xs.length ∧ G.Adj c (named xs fallback i) := by
  simp [oldNeighborIds]

theorem named_mem {W : Type*} (xs : List W) (fallback : W) {i : ℕ}
    (hi : i < xs.length) : named xs fallback i ∈ xs := by
  simpa [named, getElem?_eq_getElem hi] using List.getElem_mem hi

theorem exists_named {W : Type*} (xs : List W) (fallback : W) {w : W}
    (hw : w ∈ xs) : ∃ i < xs.length, named xs fallback i = w := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hw
  exact ⟨i, hi, by simpa [named, getElem?_eq_getElem hi] using heq⟩

theorem oldNeighborIds_count {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (hx : xs.Nodup) (fallback c : W) :
    (oldNeighborIds G xs fallback c).card =
      (xs.filter (fun w => decide (G.Adj c w))).length := by
  classical
  let f := named xs fallback
  let ids := oldNeighborIds G xs fallback c
  let old := xs.filter (fun w => decide (G.Adj c w))
  have inj : Set.InjOn f (ids : Set ℕ) := by
    intro i hi j hj h
    exact named_injective_on_indices hx fallback
      ((oldNeighborIds_spec G xs fallback c i).mp hi).1
      ((oldNeighborIds_spec G xs fallback c j).mp hj).1 h
  have image : ids.image f = old.toFinset := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨bound, adj⟩ := (oldNeighborIds_spec G xs fallback c i).mp hi
      simpa [old, f, adj] using named_mem xs fallback bound
    · intro hw
      have h : w ∈ xs ∧ G.Adj c w := by simpa [old] using hw
      obtain ⟨i, bound, hi⟩ := exists_named xs fallback h.1
      exact Finset.mem_image.mpr ⟨i, (oldNeighborIds_spec G xs fallback c i).mpr
        ⟨bound, hi.symm ▸ h.2⟩, hi⟩
  have hcard := congrArg Finset.card image
  rw [Finset.card_image_iff.mpr inj, List.toFinset_card_of_nodup (List.Pairwise.filter _ hx)] at hcard
  exact hcard

/-- Split the four actual neighbors into old numerical names and a fresh list. -/
theorem exact_growth {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4) (limit : Fintype.card W ≤ 20)
    (xs : List W) (hx : xs.Nodup) (fallback c : W) :
    ∃ ys : List W,
      (xs ++ ys).Nodup ∧ (∀ w, w ∈ ys ↔ G.Adj c w ∧ w ∉ xs) ∧
      (oldNeighborIds G xs fallback c).card + ys.length = 4 ∧ (xs ++ ys).length ≤ 20 := by
  obtain ⟨ys, hxy, hmem, hdegree, hbound⟩ := name_new_neighbors G xs hx c
  refine ⟨ys, hxy, hmem, ?_, hbound.trans limit⟩
  rwa [oldNeighborIds_count G xs hx fallback c, ← regular c]

end W141
