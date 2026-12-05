import PhysicalMinorDivisors

/-! Detect integral bases by bounded signed lifts of the binary coordinate
vectors in the actual selected rows. -/
namespace W112.SignedCoordinateLifts

open OMA.S_mo_364725 W112.DualShape W112.FinitePhysicalSelection
open W112.PhysicalIncidenceMatrix W112.DualPhysicalSurjectivity (fullDual)
open W112.PhysicalMinorDivisors

variable {I : Type*} [Fintype I] [DecidableEq I]

def Lifts (B : Matrix I I ℤ) : Prop :=
  ∀ i : I, ∃ x : I → ℤ, ∀ j : I,
    -1 ≤ (B.mulVec x) j ∧ (B.mulVec x) j ≤ 1 ∧ ((B.mulVec x) j % 2 = 1 ↔ j = i)

theorem unit_of_lifts (B : Matrix I I ℤ) (lifts : Lifts B) : IsUnit B.det := by
  classical
  choose x hx using lifts
  let weight (i : I) := (B.mulVec (x i)) i
  let C : Matrix I I ℤ := fun r i => x i r * weight i
  have right : B * C = 1 := by
    ext j i
    have entry : (B * C) j i = (B.mulVec (x i)) j * weight i := by
      change (∑ k, B j k * (x i k * weight i)) = (∑ k, B j k * x i k) * weight i
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    rw [entry]
    obtain ⟨lo, hi, parity⟩ := hx i j
    by_cases same : j = i
    · subst j
      have odd := parity.mpr rfl
      have sign : weight i = 1 ∨ weight i = -1 := by
        change (B.mulVec (x i)) i = 1 ∨ (B.mulVec (x i)) i = -1
        omega
      change weight i * weight i = (1 : Matrix I I ℤ) i i
      rcases sign with h | h <;> simp [h]
    · have even : (B.mulVec (x i)) j % 2 ≠ 1 := fun odd => same (parity.mp odd)
      have zero : (B.mulVec (x i)) j = 0 := by omega
      simp [zero, Matrix.one_apply, same]
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  refine ⟨C.mulVec v, ?_⟩
  rw [Matrix.mulVec_mulVec, right, Matrix.one_mulVec]

theorem unit_iff_lifts (B : Matrix I I ℤ) : IsUnit B.det ↔ Lifts B := by
  classical
  refine ⟨?_, unit_of_lifts B⟩
  intro unit i
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr unit)
  obtain ⟨x, eq⟩ := onto (fun j => if j=i then (1 : ℤ) else 0)
  refine ⟨x, ?_⟩
  intro j
  rw [eq]
  by_cases h : j=i <;> simp [h]

theorem extension_of_signed_lifts {m n p : ℕ} {X : Family m} (dim : m=n+(p+1)+2)
    (hn : 0<n) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v}∈X) (k : Ridge a p ↪ Chamber (fullDual X) p)
    (lifts : Lifts ((matrix a (fullDual X) p).submatrix id k)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y :=
  (board_extension_iff_ambient dim hn a cx dx vx).mpr
    ⟨k, Int.isUnit_eq_one_or (unit_of_lifts _ lifts)⟩

end W112.SignedCoordinateLifts
