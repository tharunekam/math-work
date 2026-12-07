import ShapeConstruction
import GeneratedSubfieldRank
import Mathlib.FieldTheory.AbelRuffini

namespace Erdos132.ShapeDimension

open ShapeConstruction (squaredPalette coordinates)
open ShapeField (rationalOver constructed squareClosed)
open scoped Classical

/-- Ordinary transcendence degree of the field of the displayed squared labels. -/
noncomputable def rankOf (D : Finset ℝ) : ℕ :=
  (Algebra.trdeg ℚ (Subfield.closure (D : Set ℝ))).toNat

private theorem algebraic_rank {T D : Finset ℝ} (all : ∀d∈D,d∈constructed T) :
    rankOf D≤T.card := by
  let K := Subfield.closure (T : Set ℝ)
  let R := solvableByRad K ℝ
  let L := algebraicClosure K ℝ
  let F := Subfield.closure (D : Set ℝ)
  have rclosed : squareClosed R.toSubfield := by
    intro x hx
    exact solvableByRad.rad_mem (by decide : (2:ℕ)≠0) hx
  have roots (t : ℝ) (ht : t∈T) : t∈R.toSubfield := by
    exact R.algebraMap_mem (⟨t,Subfield.subset_closure ht⟩ : K)
  have sub : F≤L.toSubfield := by
    apply Subfield.closure_le.mpr
    intro d hd
    have inR : d∈R := (all d hd) R.toSubfield rclosed roots
    exact solvableByRad_le_algClosure K ℝ inR
  -- This is the same algebraic-tower comparison used by W50
  -- DistanceAlgebraicDimension.rank_of_containment.
  let incl : F →+* L := Subfield.inclusion sub
  let f : F →ₐ[ℚ] L := { incl with commutes' := incl.map_rat_algebraMap }
  letI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun q =>
    ((algebraMap K L).map_rat_algebraMap q).symm)
  have extension : Algebra.trdeg K L = 0 := trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic K L)
  have ranks : Algebra.trdeg ℚ K + Algebra.trdeg K L = Algebra.trdeg ℚ L := trdeg_add_eq ℚ K
  rw [extension,add_zero] at ranks
  have bound : Algebra.trdeg ℚ F≤(T.card : Cardinal) := calc
    _ ≤ Algebra.trdeg ℚ L := trdeg_le_of_injective f f.injective
    _ = Algebra.trdeg ℚ K := ranks.symm
    _ ≤ _ := CircumcenterTranscendence.finite_generators T
  simpa only [rankOf,F,Cardinal.toNat_natCast] using Cardinal.toNat_le_toNat bound (by simp)

theorem normalized (A : Finset ShapeField.Site) (zero : (0,0)∈A) (one : (1,0)∈A) :
    (rankOf (squaredPalette A)+3)^2≤8*(squaredPalette A).card+1 := by
  obtain ⟨T,_inside,bound,sites⟩ := ShapeConstruction.sparse_own_coordinates A zero one
  have degree := algebraic_rank (D:=squaredPalette A) (T:=T)
    (fun _ hd => ShapeConstruction.palette_in_field sites hd)
  calc
    _ ≤ (T.card+3)^2 := by gcongr
    _ ≤ _ := bound

#print axioms normalized

end Erdos132.ShapeDimension
