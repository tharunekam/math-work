import W868Draft.FullChromaticLayers

/-! # Finite resistant colour blocks
Finite Folkman instances give resistant blocks for the chromatic layer construction. -/

set_option autoImplicit false
set_option warningAsError true

namespace W868.FullChromaticLayers
open SimpleGraph
universe u

/-- Finite Folkman supplies an edge outside arbitrary triangle-free layers.
The layers may contain edges outside the host and the indexing type may be empty. -/
def FiniteCoverTheorem : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (Y : Type u) (_ : Fintype Y) (F : SimpleGraph Y), F.CliqueFree 4 ∧
    ∀ T : Fin n → SimpleGraph Y, (∀ i, (T i).CliqueFree 3) → F ≠ ⨆ i, T i

theorem finite_resistant_block_of (finiteCover : FiniteCoverTheorem.{u}) (A : Type) (hA : Finite A) :
    ∃ (Y : Type u) (_ : Fintype Y) (F : SimpleGraph Y), F.CliqueFree 4 ∧
      ∀ T : A → SimpleGraph Y, (∀ i, (T i).CliqueFree 3) →
        ∃ a b, F.Adj a b ∧ ∀ i, ¬ (T i).Adj a b := by
  classical
  let : Finite A := hA
  let : Fintype A := Fintype.ofFinite A
  let e := Fintype.equivFin (Option A)
  have positive : 1 ≤ Fintype.card (Option A) := by
    rw [Fintype.card_option]
    omega
  obtain ⟨Y, fy, F, clean, forbid⟩ :=
    finiteCover (Fintype.card (Option A)) positive
  refine ⟨Y, fy, F, clean, ?_⟩
  intro T free
  let Z : Option A → SimpleGraph Y := fun q => q.elim ⊥ (fun i => F ⊓ T i)
  have cleanZ (q : Option A) : (Z q).CliqueFree 3 := by
    cases q with
    | none => exact SimpleGraph.cliqueFree_bot (by decide)
    | some i => exact (free i).anti inf_le_right
  have subZ (q : Option A) : Z q ≤ F := by
    cases q with
    | none => exact bot_le
    | some i => exact inf_le_left
  by_contra bad
  have cover {x y : Y} (xy : F.Adj x y) : ∃ i, (T i).Adj x y := by
    by_contra no
    exact bad ⟨x, y, xy, fun i hi => no ⟨i, hi⟩⟩
  apply forbid (fun j => Z (e.symm j)) (fun j => cleanZ (e.symm j))
  ext x y
  rw [SimpleGraph.iSup_adj]
  constructor
  · intro xy
    obtain ⟨i, hi⟩ := cover xy
    refine ⟨e (some i), ?_⟩
    rw [e.symm_apply_apply]
    exact ⟨xy, hi⟩
  · rintro ⟨j, hj⟩
    exact subZ (e.symm j) hj

/-- Using the accepted finite Folkman construction, only the vertex-monochromatic
copy property for finite K4-free graphs remains an input. This does not assert
that such a copy exists in a specified host for arbitrary small vertex palettes. -/
theorem resistant_of_vertex_copies_of (finiteCover : FiniteCoverTheorem.{u}) {X : Type u} (bound : Cardinal.{u}) (G : SimpleGraph X)
    (copies : ∀ (Y : Type u) (_ : Fintype Y) (F : SimpleGraph Y), F.CliqueFree 4 →
      ∀ (P : Type u), Cardinal.mk P < bound → ∀ paint : X → P,
        ∃ f : Y → X, (∀ a b, F.Adj a b → G.Adj (f a) (f b)) ∧
          ∀ a b, paint (f a) = paint (f b)) :
    Resistant bound G := by
  apply resistant_of_ramsey bound G
  intro A hA
  obtain ⟨Y, fy, F, clean, miss⟩ := finite_resistant_block_of.{u} finiteCover A hA
  exact ⟨Y, F, miss, copies Y fy F clean⟩

end W868.FullChromaticLayers

#print axioms W868.FullChromaticLayers.finite_resistant_block_of
#print axioms W868.FullChromaticLayers.resistant_of_vertex_copies_of
