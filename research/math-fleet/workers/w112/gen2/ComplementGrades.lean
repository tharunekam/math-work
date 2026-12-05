import AbsoluteGradeComplex
import DualRelative

/-! Canonical relabeling from complementary face cardinality to the physical
absolute grade. This compares the actual zero extensions, including the
augmented empty simplex. -/
namespace W112.ComplementGrades

open OMA.S_mo_364725 W112.SignedComplement
open W112.DualRelative (Family DualBasis extendDual dualCoboundary)

variable {m q l : ℕ}

def Matches (X K : Family m) : Prop :=
  ∀ t : Face m, t∈K ↔ tᶜ∉ W112.DualRelative.augmented X

private theorem size_sum (t : Face m) : t.card+tᶜ.card=m := by
  have h := Finset.card_add_card_compl t
  rw [Fintype.card_fin] at h
  exact h

private theorem same_grade {X K : Family m} (h : Matches X K) (d : q+l=m)
    (t : Face m) :
    (tᶜ.card=q ∧ tᶜ∉W112.DualRelative.augmented X) ↔ (t∈K ∧ t.card=l) := by
  have eq := size_sum t
  constructor
  · rintro ⟨sz,off⟩
    exact ⟨(h t).mpr off,by omega⟩
  · rintro ⟨mem,sz⟩
    exact ⟨by omega,(h t).mp mem⟩

/-- Both indexing conventions label precisely the same physical simplex. -/
def faceEquiv {X K : Family m} (h : Matches X K) (d : q+l=m) :
    DualBasis X q ≃ W112.AbsoluteGradeComplex.Faces K l where
  toFun s := ⟨s.val,(same_grade h d s.val).mp s.property⟩
  invFun t := ⟨t.val,(same_grade h d t.val).mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate relabeling on the finite integer modules. -/
def coordinateEquiv {X K : Family m} (h : Matches X K) (d : q+l=m) :
    (DualBasis X q → ℤ) ≃ₗ[ℤ] (W112.AbsoluteGradeComplex.Faces K l → ℤ) where
  toFun c t := c ((faceEquiv h d).symm t)
  invFun u s := u (faceEquiv h d s)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two integer coordinates give identical full-simplex chains pointwise. -/
theorem extend_coordinateEquiv {X K : Family m} (h : Matches X K) (d : q+l=m)
    (c : DualBasis X q → ℤ) :
    W112.AbsoluteGradeComplex.extend (coordinateEquiv h d c) = extendDual X q c := by
  funext t
  by_cases ok : tᶜ.card=q ∧ tᶜ∉W112.DualRelative.augmented X
  · have mem := (same_grade h d t).mp ok
    simp only [W112.AbsoluteGradeComplex.extend,extendDual,dif_pos ok,dif_pos mem]
    rfl
  · have off : ¬(t∈K ∧ t.card=l) := fun z => ok ((same_grade h d t).mpr z)
    simp only [W112.AbsoluteGradeComplex.extend,extendDual,dif_neg ok,dif_neg off]

/-- Under grade reversal the actual registered physical boundaries agree. -/
theorem boundary_coordinateEquiv {X K : Family m} (h : Matches X K)
    (d : q+(l+1)=m) (c : DualBasis X q → ℤ) :
    W112.AbsoluteGradeComplex.boundary K l (coordinateEquiv h d c) =
      coordinateEquiv h (show (q+1)+l=m by omega)
        (fun t : DualBasis X (q+1) => bd (extendDual X q c) t.val) := by
  funext t
  change bd (W112.AbsoluteGradeComplex.extend (coordinateEquiv h d c)) t.val =
    bd (extendDual X q c) t.val
  rw [extend_coordinateEquiv]

/-- Above the ground cardinality the complementary coordinate module vanishes. -/
theorem zero_above (X : Family m) (large : m<q) (c : DualBasis X q → ℤ) : c=0 := by
  funext t
  have eq := size_sum t.val
  have deg := t.property.1
  omega

private theorem cobd_zero (X : Family m) (p : ℕ) : dualCoboundary X p 0=0 := by
  funext t
  simp [dualCoboundary,cobd,extendDual]

/-- Complementary cochains are automatically exact in indices q≥m, including
the case where the last target basis still has its empty simplex. -/
theorem exact_above (X : Family m) (bound : m≤q) :
    Function.Exact (dualCoboundary X (q+1)) (dualCoboundary X q) := by
  intro c
  have z : c=0 := zero_above X (by omega) c
  constructor
  · intro _
    exact ⟨0,(cobd_zero X (q+1)).trans z.symm⟩
  · intro _
    rw [z,cobd_zero]

end W112.ComplementGrades
