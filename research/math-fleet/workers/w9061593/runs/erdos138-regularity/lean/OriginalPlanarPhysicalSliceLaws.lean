import StraightenPooledPlanarFrequencies
import OriginalAnchoredPhysicalSites

open Finset Classical E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- Reindex the horizontal coordinate and the selected physical height
progression in the original marked domain. The six-Freiman law applies
at every single original physical height, including empty slices. -/
theorem original_planar_physical_slice_laws {I : Type*} {p pOut H : ℕ} [Fact p.Prime]
    (A : Finset ((Fin 1 → ZMod p) × ZMod p))
    (F : (Fin 1 → ZMod p) → ZMod p → I → ZMod pOut) (y q : ZMod p)
    (laws : ∀ z (i : Fin 1) w, IsAddFreimanHom 6 {t | (Function.update w i t,z) ∈ A}
      Set.univ (fun t => F (Function.update w i t) z)) :
    let physical := fun z : ZMod p × Fin H => (originalOneCoordinate z.1,y+z.2.val • q)
    ∀ h : Fin H, IsAddFreimanHom 6 {x : ZMod p | physical (x,h) ∈ A} Set.univ
      (fun x => F (originalOneCoordinate x) (y+h.val • q)) := by
  have update (t : ZMod p) : Function.update (0 : Fin 1 → ZMod p) 0 t=originalOneCoordinate t := by
    funext j
    rw [Subsingleton.elim j 0]
    simp [originalOneCoordinate]
  intro physical h
  simpa only [physical,update] using laws (y+h.val • q) 0 0

/-- Every site in a genuine package still lies in the actual original
domain, after any simultaneous one-dimensional physical reindexing. -/
theorem original_planar_index_marks_inside {I : Type*} {p W H : ℕ} [Fact p.Prime]
    (A : Finset ((Fin 1 → ZMod p) × ZMod p)) (F : (Fin 1 → ZMod p) → ZMod p → I → ZMod pOut)
    (axes : List (Equiv.Perm (Fin 1))) (v : ℕ) (r : ℝ) (c : TruePhysicalChartPackage 0 p I)
    (g : c.genuine A F axes v r) (x y q : ZMod p) (S : Finset (Fin W × Fin H))
    (sourced : ∀ w ∈ S, (originalOneCoordinate (x+w.1.val • q),y+w.2.val • q) ∈ c.sites) :
    ∀ w ∈ S, (originalOneCoordinate (x+w.1.val • q),y+w.2.val • q) ∈ A := by
  have sub := (original_anchored_physical_sites c.origin c.directions c.heights A g.2.2.2.1).1
  exact fun w hw => sub (sourced w hw)

end E138Regularity.PhysicalProbeSampling
