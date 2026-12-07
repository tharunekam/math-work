import Mathlib

namespace Erdos132.TorsionConductor

/-- An integral exponent minor, reduced in the cyclic exponent ring, kills
the whole phase vector after multiplication by its determinant. -/
theorem determinant_annihilates {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (C : Matrix ι ι R) (y : ι → R) (zero : C.mulVec y = 0) :
    ∀ i, C.det * y i = 0 := by
  have h := congrArg (fun v => C.adjugate.mulVec v) zero
  change C.adjugate.mulVec (C.mulVec y) = C.adjugate.mulVec 0 at h
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  intro i
  exact congrFun h i

/-- Clearing denominators of the two anchor spokes gives reciprocal lens
units over any commutative ring, including the Laurent polynomial ring. -/
theorem lens_polynomial {R : Type*} [CommRing R] (P Q : R)
    (same : Q*(P-1) = P) : (P-1)*(Q-1)=1 := by
  linear_combination same

/-- The opposite-pair partition for the four-site rhombus yields this
3-torsion conclusion after the Mann exponent 2 has been applied. -/
theorem diamond_minor {R : Type*} [CommRing R] (a b c d : R)
    (one : a+d=0) (two : -2*a+d=0) (three : c=0) (four : -a+b=0) :
    3*a=0 ∧ 3*b=0 ∧ 3*c=0 ∧ 3*d=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination one-two
  · linear_combination one-two+3*four
  · rw [three,mul_zero]
  · linear_combination 2*one+two

theorem degrees_of_subsum {ι : Type*} (w : ι → ℤ) (S : Finset ι)
    (c : ℤ) (same : ∀ i ∈ S, w i = c) (a : ι → ℂ) (t : ℂ)
    (zero : ∑ i ∈ S, a i = 0) :
    ∑ i ∈ S, a i*t^(w i) = 0 := by
  calc
    ∑ i ∈ S, a i*t^(w i) = ∑ i ∈ S, a i*t^c :=
      Finset.sum_congr rfl (fun i hi => by rw [same i hi])
    _ = (∑ i ∈ S, a i)*t^c := (Finset.sum_mul ..).symm
    _ = 0 := by rw [zero,zero_mul]

#print axioms determinant_annihilates
#print axioms lens_polynomial
#print axioms diamond_minor
#print axioms degrees_of_subsum

end Erdos132.TorsionConductor
