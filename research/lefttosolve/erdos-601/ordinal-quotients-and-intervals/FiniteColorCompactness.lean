import Mathlib.Combinatorics.Compactness
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace OrdinalRay

open Set SimpleGraph

/-- The de Bruijn–Erdős compactness theorem for a fixed finite palette,
using Mathlib's Rado selection principle. This includes the empty palette. -/
theorem colorable_iff_every_finite_induced {V : Type} (G : SimpleGraph V) (n : ℕ) :
    G.Colorable n ↔ ∀ F : Finset V, (G.induce (F : Set V)).Colorable n := by
  classical
  constructor
  · rintro ⟨c⟩ F
    exact ⟨SimpleGraph.Coloring.mk (fun x => c x.val) (fun edge => c.valid edge)⟩
  · intro localColor
    let c (F : Finset V) : (G.induce (F : Set V)).Coloring (Fin n) := Classical.choice (localColor F)
    obtain ⟨χ, agree⟩ := Finset.rado_selection_subtype (β := fun _ : V => Fin n)
      (fun F x => c F x)
    refine ⟨SimpleGraph.Coloring.mk χ ?_⟩
    intro x y edge
    let pair : Finset V := {x,y}
    let vx : pair := ⟨x,by simp [pair]⟩
    let vy : pair := ⟨y,by simp [pair]⟩
    obtain ⟨F,sub,matchColor⟩ := agree pair
    have first := matchColor vx
    have second := matchColor vy
    exact fun same => (c F).valid (show (G.induce (F : Set V)).Adj (Set.inclusion sub vx)
      (Set.inclusion sub vy) from edge) (first.symm.trans (same.trans second))

/-- If every fixed finite palette fails, every prescribed palette already
fails on a finite induced subgraph. -/
theorem finite_chromatic_obstruction {V : Type} (G : SimpleGraph V) (n : ℕ) (bad : ¬ G.Colorable n) :
    ∃ F : Finset V, ¬ (G.induce (F : Set V)).Colorable n := by
  have absent := (colorable_iff_every_finite_induced G n).not.mp bad
  exact Classical.not_forall.mp absent

end OrdinalRay

#print axioms OrdinalRay.colorable_iff_every_finite_induced
#print axioms OrdinalRay.finite_chromatic_obstruction
