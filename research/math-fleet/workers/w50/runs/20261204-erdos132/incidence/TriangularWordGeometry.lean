import TriangularWordCatalogue
import ThirteenCutCore
import EisensteinPlanarSites
import Mathlib.Tactic

namespace Erdos132.TriangularWordGeometry

open Erdos132.TriangularModels (Point distSq normSq)
open Erdos132.TriangularWordModels (Model Valid point digit)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ThirteenCuts (Vertex colour)

def reflect (p : Point) : EisensteinTernary.Site := (p.1,-p.2)

private theorem reflect_injective : Function.Injective reflect := by
  intro p q h
  have twice (x : Point) : reflect (reflect x) = x := by
    obtain ⟨a,b⟩ := x
    simp [reflect]
  exact (twice p).symm.trans ((congrArg reflect h).trans (twice q))

noncomputable def embed (p : Point) : Plane := EisensteinPlanarFamily.embed (reflect p)

theorem embed_injective : Function.Injective embed :=
  EisensteinPlanarFamily.embed_injective.comp reflect_injective

theorem metric (p q : Point) : sqDist (embed p) (embed q)=(distSq p q : ℝ) := by
  have exactNorm : EisensteinTernary.normSq (reflect p) (reflect q)=distSq p q := by
    unfold EisensteinTernary.normSq reflect distSq normSq
    dsimp only
    ring
  calc
    _ = (EisensteinTernary.normSq (reflect p) (reflect q) : ℝ) :=
      (EisensteinPlanarFamily.embed_norm (reflect p) (reflect q)).symm
    _ = _ := congrArg (fun n : ℤ => (n:ℝ)) exactNorm

noncomputable def placement (m : Model) (valid : Valid m) : Vertex ↪ Plane where
  toFun i := embed (point m i)
  inj' := by
    intro i j eq
    by_contra diff
    exact valid.2.2.2.2.2.1 i j diff (embed_injective eq)

/-- Every database-ordered digit on each of the 322 representatives gives
the actual squared Euclidean distance in the explicit lattice placement. -/
theorem exact_lengths (group : List Model) (hg : group∈TriangularWordCatalogue.groups)
    (m : Model) (hm : m∈group) :
    ∃ f : Vertex ↪ Plane, ∀ i j : Vertex, i<j → ∃ k : ℤ,
      m.palette[colour m.word i j]?=some k ∧ sqDist (f i) (f j)=(k:ℝ) := by
  let valid := TriangularWordCatalogue.all_valid group hg m hm
  refine ⟨placement m valid,?_⟩
  intro i j before
  exact ⟨distSq (point m i) (point m j), valid.2.2.2.2.2.2 i j before, metric _ _⟩

end Erdos132.TriangularWordGeometry
#print axioms Erdos132.TriangularWordGeometry.embed_injective
#print axioms Erdos132.TriangularWordGeometry.metric
#print axioms Erdos132.TriangularWordGeometry.exact_lengths
