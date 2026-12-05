import OmittedChamberCriterion

/-! A unit minor of actual higher boundaries on just the omitted chambers
suffices for the original. A private higher coface per omitted chamber is
one direct certificate. -/
namespace W112.ComplementaryCofaces

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.DualShape
open W112.FinitePhysicalSelection W112.PhysicalIncidenceMatrix
open W112.PhysicalColumnRelations W112.OmittedChamberCriterion
open W112.DualPhysicalSurjectivity (fullDual)

variable {R C H : Type*}

abbrev Omitted (k : R ↪ C) := {c : C // c ∉ Set.range k}

theorem prescribes_of_coface_surjection [Fintype R] [Fintype C] [Fintype H] [DecidableEq C]
    (D : Matrix C H ℤ) (k : R ↪ C) (l : Omitted k ↪ H)
    (onto : Function.Surjective (D.submatrix (fun t : Omitted k => t.val) l).mulVec) :
    PrescribesOmitted D k := by
  classical
  intro f
  obtain ⟨x,hx⟩ := onto (fun t => f t.val)
  let B := D.submatrix (fun t : Omitted k => t.val) id
  obtain ⟨z,_,hz⟩ := lift_selected B l x
  exact ⟨z,fun t ht => congrFun (hz.trans hx) ⟨t,ht⟩⟩

theorem prescribes_of_coface_unit [Fintype R] [Fintype C] [Fintype H] [DecidableEq C]
    (D : Matrix C H ℤ) (k : R ↪ C) (l : Omitted k ↪ H)
    (unit : IsUnit (D.submatrix (fun t : Omitted k => t.val) l).det) :
    PrescribesOmitted D k :=
  prescribes_of_coface_surjection D k l
    (Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr unit))

theorem extension_of_complementary_unit {m n p : ℕ} {X : Family m} (dim : m=n+(p+1)+2)
    (hn : 0<n) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m,{v}∈X) (ax : Acyclic X)
    (k : Ridge a p ↪ Chamber (fullDual X) p) (l : Omitted k ↪ Chamber (fullDual X) (p+1))
    (unit : IsUnit (((nextMatrix (fullDual X) p).submatrix (fun t : Omitted k => t.val) l).det)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=n → s ∈ Y :=
  (extension_iff_omitted dim hn a cx dx vx ax).mpr ⟨k,prescribes_of_coface_unit _ k l unit⟩

/-- Each selected higher simplex contains its designated omitted face,
and every other omitted face is absent from that same simplex. -/
theorem private_cofaces_prescribe {m p : ℕ} (a : Fin m) (Y : Family m)
    (k : Ridge a p ↪ Chamber Y p) (l : Omitted k ↪ Chamber Y (p+1))
    (add : Omitted k → Fin m) (fresh : ∀ i, add i ∉ i.val.val)
    (face : ∀ i,insert (add i) i.val.val=(l i).val)
    (privateFace : ∀ i j : Omitted k,i ≠ j → ¬i.val.val ⊆ (l j).val) :
    PrescribesOmitted (nextMatrix Y p) k := by
  classical
  apply prescribes_of_coface_surjection _ k l
  intro f
  let w (i : Omitted k) := sgn (l i).val (add i)
  refine ⟨fun i => w i*f i,?_⟩
  funext i
  let r : Ridge (add i) (p+1) := ⟨i.val.val,i.val.property.2,fresh i⟩
  change (∑ j : Omitted k,nextMatrix Y p i.val (l j)*(w j*f j))=f i
  rw [Finset.sum_eq_single i]
  · have pivot : nextMatrix Y p i.val (l i)=w i :=
      actual_incidence (add i) Y (p+1) r (l i) (add i) (fresh i) (face i)
    rw [pivot,←mul_assoc,show w i*w i=1 from sgn_square _ _,one_mul]
  · intro j _ diff
    have zero : nextMatrix Y p i.val (l j)=0 :=
      missing_incidence (add i) Y (p+1) r (l j) (privateFace i j diff.symm)
    rw [zero,zero_mul]
  · simp

end W112.ComplementaryCofaces
