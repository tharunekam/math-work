import SharpConstruction
import IntrinsicShape

namespace Erdos132.SharpShape

open ShapeConstruction (squaredPalette)
open ShapeField (Site constructed squareClosed)
open ShapeDimension (rankOf)
open ShapeNormalization (ratios transform)
open ShapeRareDistances (Plane point point_injective physicalRatio)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem algebraic_rank {T D : Finset ℝ} (all : ∀d∈D,d∈constructed T) :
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

theorem normalized (A : Finset Site) (zero : (0,0)∈A) (one : (1,0)∈A) :
    SharpBudget.minimum2 (rankOf (squaredPalette A))≤2*(squaredPalette A).card := by
  obtain ⟨T,_inside,bound,known⟩ := SharpConstruction.sparse_own_coordinates A zero one
  apply le_trans _ bound
  exact SharpBudget.mono (algebraic_rank (D:=squaredPalette A) (T:=T)
    (fun _ hd => ShapeConstruction.palette_in_field known hd))

theorem arbitrary_shape (A : Finset Site) {p q : Site} (hp : p∈A) (hq : q∈A) (apart : p≠q) :
    SharpBudget.minimum2 (rankOf (ratios A p q))≤2*(squaredPalette A).card := by
  let B := A.image (transform p q)
  have h0 : (0,0)∈B := by
    rw [←ShapeNormalization.anchor_zero p q]
    exact Finset.mem_image_of_mem _ hp
  have h1 : (1,0)∈B := by
    rw [←ShapeNormalization.anchor_one apart]
    exact Finset.mem_image_of_mem _ hq
  have bound := normalized B h0 h1
  rw [show squaredPalette B=ratios A p q from ShapeNormalization.palette A apart] at bound
  have size : (ratios A p q).card≤(squaredPalette A).card := Finset.card_image_le
  omega

theorem intrinsic (A : Finset Plane) (two : 2≤A.card) :
    SharpBudget.minimum2 (IntrinsicShape.rank A) ≤ 2*(A.offDiag.image (fun e => dist e.1 e.2)).card := by
  obtain ⟨p,hp,q,hq,apart⟩ := Finset.one_lt_card.mp two
  have prior := arbitrary_shape (A.image point) (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)
    (show point p≠point q from fun eq => apart (point_injective eq))
  rw [ShapeRareDistances.actual_ratios] at prior
  rw [IntrinsicShape.equals_anchor A hp hq apart]
  exact prior.trans (Nat.mul_le_mul_left _ (ShapeRareDistances.cardinal A))

theorem rare_count (A : Finset Plane) (two : 2≤A.card) :
    SharpBudget.minimum2 (IntrinsicShape.rank A)+2 ≤ 2*((rareDistances A).card+A.card/2) := by
  have high := intrinsic A two
  have total := FrequencyBudget.distinct_lt_rare_add_half A two
  omega

theorem two_rare (A : Finset Plane) (two : 2≤A.card)
    (high : 2*(A.card/2)<SharpBudget.minimum2 (IntrinsicShape.rank A)) : 2≤(rareDistances A).card := by
  have bound := rare_count A two
  omega

#print axioms normalized
#print axioms arbitrary_shape
#print axioms intrinsic
#print axioms rare_count
#print axioms two_rare

end Erdos132.SharpShape
