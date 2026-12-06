import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! Analytic complex points of the reduced induced subscheme on a closed set.
The complex-point embedding and its range description are supplied by the
HodgeConjecture library. -/

namespace AlgebraicGeometry.ClosedComplexLocus

open CategoryTheory TopologicalSpace Point

variable (B : Over (Spec (CommRingCat.of ℂ))) (Z : Closeds B.left)

/-- The vanishing ideal sheaf of the closed set with its induced structural map. -/
noncomputable def scheme : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫ B.hom)

/-- The induced closed subscheme carries the donor's reduced structure. -/
instance scheme_isReduced : IsReduced (scheme B Z).left :=
  AlgebraicGeometry.reducedClosedSubscheme_isReduced Z

/-- Inclusion of the corresponding closed subscheme over the complex base. -/
noncomputable def inclusion : scheme B Z ⟶ B :=
  Over.homMk (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι rfl

instance inclusion_isClosedImmersion : IsClosedImmersion (inclusion B Z).left :=
  AlgebraicGeometry.reducedClosedSubschemeι_isClosedImmersion Z

/-- Ambient complex points whose underlying scheme point belongs to the closed set. -/
def locus : Set (ComplexPoint B) := {y | y.underlying ∈ Z}

theorem scheme_range : Set.range (inclusion B Z).left = (Z : Set B.left) := calc
  _ = ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set B.left) :=
    (Scheme.IdealSheafData.vanishingIdeal Z).range_subschemeι
  _ = (Z : Set B.left) := rfl

theorem range_inclusion : Set.range (Point.map (inclusion B Z)) = locus B Z :=
  (ComplexPoint.range_map_of_closedImmersion (inclusion B Z)).trans
    (congrArg (fun S : Set B.left => {y : ComplexPoint B | y.underlying ∈ S})
      (scheme_range B Z))

theorem isClosed_locus : IsClosed (locus B Z) := by
  rw [← range_inclusion B Z]
  exact ComplexPoint.isClosed_range_map_of_closedImmersion (inclusion B Z)

/-- The analytic topology on the closed subscheme is the subspace topology
on the prescribed ambient locus. -/
noncomputable def homeomorph : ComplexPoint (scheme B Z) ≃ₜ locus B Z :=
  (ComplexPoint.isEmbedding_map_of_closedImmersion (inclusion B Z)).toHomeomorph.trans
    (Homeomorph.setCongr (range_inclusion B Z))

@[simp] theorem homeomorph_apply_val (x : ComplexPoint (scheme B Z)) :
    (homeomorph B Z x).val = Point.map (inclusion B Z) x := rfl

end AlgebraicGeometry.ClosedComplexLocus
