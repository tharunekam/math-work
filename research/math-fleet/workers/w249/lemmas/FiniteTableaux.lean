import HookModel
import Mathlib.Data.Fintype.Pi

namespace TableauFleet

open OMA.S_mo_270482

/-- Restriction to diagram cells determines a bounded tableau, since all
off-diagram entries are zero in Mathlib's definition. -/
instance finiteBoundedTableau (shape : YoungDiagram) (k : ℕ) :
    Finite (BoundedTableau shape k) := by
  let entries (t : BoundedTableau shape k) (c : ↥shape.cells) : Fin k :=
    ⟨t.val c.val.1 c.val.2, t.property c.val c.property⟩
  refine Finite.of_injective entries ?_
  intro t u h
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases inside : (i,j) ∈ shape.cells
  · exact congrArg Fin.val (congrFun h ⟨(i,j), inside⟩)
  · exact (t.val.zeros inside).trans (u.val.zeros inside).symm

instance finiteStandardTableau (cells : Finset Cell) : Finite (StandardTableau cells) := by
  let entries (t : StandardTableau cells) : ↥cells → Fin cells.card := fun c => t.val c
  refine Finite.of_injective entries ?_
  intro t u h
  apply Subtype.ext
  exact Equiv.ext (congrFun h)

/-- A row-index filling witnesses nonemptiness throughout the given alphabet. -/
theorem nonemptyBoundedTableau (shape : YoungDiagram) (k : ℕ)
    (rows : ∀ c ∈ shape.cells, c.1 < k) : Nonempty (BoundedTableau shape k) := by
  refine ⟨SemistandardYoungTableau.highestWeight shape, ?_⟩
  intro c hc
  have hmem : (c.1,c.2) ∈ shape := hc
  simpa only [SemistandardYoungTableau.highestWeight_apply, if_pos hmem] using rows c hc

theorem nonemptyHookTabloid (s : Finset Cell) : Nonempty (HookTabloid s) :=
  ⟨fun c => ⟨0, hookLength_pos s c.val⟩⟩

theorem nonemptyContentTabloid (k : ℕ) (s : Finset Cell)
    (rows : ∀ c ∈ s, c.1 < k) : Nonempty (ContentTabloid k s) := by
  refine ⟨fun c => ⟨0, ?_⟩⟩
  have h := rows c.val c.property
  unfold contentLength
  omega

end TableauFleet
