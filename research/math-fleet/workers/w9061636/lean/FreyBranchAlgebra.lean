import FreyClusterLifts
import FreyBranchQuintic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdjoinRoot

open Polynomial

namespace BealCM

/-- Finite free modules over an adically complete ring are complete. The comparison
maps are the canonical coordinatewise completion maps. -/
theorem complete_of_coordinate_basis {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I R] {n : ℕ} (B : Module.Basis (Fin n) R M) :
    IsAdicComplete I M := by
  let e := B.equivFun
  let p := (AdicCompletion.congr I e).toEquiv.trans (AdicCompletion.piEquivFin I n).toEquiv
  have natural (x : M) (i : Fin n) :
      p (AdicCompletion.of I M x) i = AdicCompletion.of I R (e x i) := by
    change (AdicCompletion.piEquivFin I n ((AdicCompletion.congr I e)
      (AdicCompletion.of I M x))) i = _
    rw [AdicCompletion.piEquivFin_apply, AdicCompletion.congr_apply, AdicCompletion.map_of]
    rfl
  apply AdicCompletion.of_bijective_iff.mp
  constructor
  · intro x y h
    apply e.injective
    funext i
    apply (AdicCompletion.of_bijective I R).1
    rw [← natural,← natural,h]
  · intro x
    choose coords hcoords using fun i : Fin n => (AdicCompletion.of_bijective I R).2 (p x i)
    refine ⟨e.symm coords,p.injective ?_⟩
    funext i
    rw [natural]
    simpa using hcoords i

/-- Principal divisibility of scalars descends through a free algebra whose
chosen basis contains the identity element. -/
private theorem scalar_divisibility {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (B : Module.Basis ι R A) (i : ι) (hi : B i = 1) (d z : R)
    (h : algebraMap R A d ∣ algebraMap R A z) : d ∣ z := by
  classical
  have scalar (x : R) : B.repr (algebraMap R A x) i = x := by
    rw [show algebraMap R A x = x • B i by rw [hi,Algebra.smul_def,mul_one], map_smul]
    simp [Finsupp.smul_apply]
  obtain ⟨v,hv⟩ := h
  have eq := congrArg (fun w : A => B.repr w i) hv
  change B.repr (algebraMap R A z) i = B.repr (algebraMap R A d*v) i at eq
  rw [scalar,← Algebra.smul_def,map_smul] at eq
  exact ⟨B.repr v i, by simpa [Finsupp.smul_apply] using eq⟩

/-- Construct a non-base-field root already in the integral free algebra
obtained by adjoining a Kummer radical. The no-fifth-root test is modulo 25, so the
argument works before passing to a fraction field. -/
theorem clustered_root_in_quintic_algebra {R : Type*} [CommRing R] [Nontrivial R]
    [IsAdicComplete (Ideal.span ({5} : Set R)) R]
    (k a : R) (ha : IsUnit a) (hno : ∀ x : R, ¬(25:R) ∣ x^5-a) :
    let P : R[X] := X^5-C a
    let A := AdjoinRoot P
    ∃ r : A, (5:A) ∣ r-AdjoinRoot.root P ∧
      r^6+50*(algebraMap R A k)*r^3-(algebraMap R A a)*r+125*(algebraMap R A k)^2=0 ∧
      (25:A) ∣ r^5-algebraMap R A a ∧ ∀ t : R, algebraMap R A t ≠ r := by
  let P : R[X] := X^5-C a
  let A := AdjoinRoot P
  let I : Ideal R := Ideal.span {5}
  have hm : P.Monic := monic_X_pow_sub_C a (by decide : 5≠0)
  let PB := AdjoinRoot.powerBasis' hm
  have hs : IsAdicComplete I A := complete_of_coordinate_basis I PB.basis
  letI : IsAdicComplete (Ideal.span ({5} : Set A)) A := by
    have ht := (IsAdicComplete.map_algebraMap_iff (I := I) (S := A) (M := A)).2 hs
    simpa [I,Ideal.map_span,Set.image_singleton] using ht
  have hb : (AdjoinRoot.root P)^5=algebraMap R A a := by
    have h := AdjoinRoot.mk_self (f := P)
    change AdjoinRoot.mk P (X^5-C a) = 0 at h
    simpa only [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] using h
  obtain ⟨r,hr,hF,hq⟩ := frey_root_near_kummer (algebraMap R A k) (algebraMap R A a)
    (AdjoinRoot.root P) hb (ha.map (algebraMap R A))
  refine ⟨r,hr,hF,hq,?_⟩
  intro t ht
  apply hno t
  have hn : 0 < PB.dim := by
    change 0 < P.natDegree
    rw [show P.natDegree=5 from natDegree_X_pow_sub_C]
    decide
  let i : Fin PB.dim := ⟨0,hn⟩
  have hi : PB.basis i=1 := by rw [PB.basis_eq_pow]; simp [i]
  apply scalar_divisibility PB.basis i hi
  simpa only [map_sub,map_pow,map_ofNat,ht] using hq


local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- In the registered residue classes, the matching nonrational root exists in
the actual rank-five algebra over the 5-adic integers. -/
theorem registered_frey_root_in_quintic_algebra (k y : ℤ)
    (hc : y^4 % 25 = 11 ∨ y^4 % 25 = 21) :
    let P : Polynomial ℤ_[5] := X^5 - C (-12*(y : ℤ_[5]))
    let A := AdjoinRoot P
    ∃ r : A, (5:A) ∣ r-AdjoinRoot.root P ∧
      r^6+50*(algebraMap ℤ_[5] A (k : ℤ_[5]))*r^3-
        (algebraMap ℤ_[5] A (-12*(y : ℤ_[5])))*r+125*(algebraMap ℤ_[5] A (k : ℤ_[5]))^2=0 ∧
      (25:A) ∣ r^5-algebraMap ℤ_[5] A (-12*(y : ℤ_[5])) ∧
      ∀ t : ℤ_[5], algebraMap ℤ_[5] A t ≠ r := by
  letI : IsAdicComplete (Ideal.span ({5} : Set ℤ_[5])) ℤ_[5] := by
    rw [← PadicInt.maximalIdeal_eq_span_p (p := 5)]
    infer_instance
  apply clustered_root_in_quintic_algebra (k : ℤ_[5]) (-12*(y : ℤ_[5]))
  · simpa using registered_parameter_unit y hc
  · intro x hx
    obtain ⟨v,hv⟩ := hx
    let red : ℤ_[5] →+* ZMod 25 := PadicInt.toZModPow 2
    have h := congrArg red hv
    apply fifth_root_mod25_excluded y hc (red x)
    simpa [red,sub_eq_zero] using h

#print axioms registered_frey_root_in_quintic_algebra

end BealCM

#print axioms BealCM.complete_of_coordinate_basis
#print axioms BealCM.clustered_root_in_quintic_algebra
