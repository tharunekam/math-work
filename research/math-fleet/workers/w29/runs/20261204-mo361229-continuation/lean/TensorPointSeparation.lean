import FiniteResidueFields
import Mathlib.RingTheory.Flat.Domain
import Mathlib.RingTheory.RingHom.FiniteType

namespace ProfiniteDomain.IntegerCompletion

open scoped TensorProduct

private theorem canonicalIntFiniteType {A : Type*} [CommRing A] {a : Algebra ℤ A}
    (h : @Algebra.FiniteType ℤ A _ _ a) :
    @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A) :=
  (congrArg (fun b : Algebra ℤ A => @Algebra.FiniteType ℤ A _ _ b)
    (Subsingleton.elim a (Ring.toIntAlgebra A))).mp h

/-- Two elements of a torsion-free abelian group that are both nonzero have
nonzero pure tensor over the integers. -/
theorem int_tmul_ne_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.IsTorsionFree ℤ A] [Module.IsTorsionFree ℤ B]
    {a : A} {b : B} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊗ₜ[ℤ] b ≠ 0 := by
  have h₁ : LinearIndependent ℤ (fun _ : Unit => a) := linearIndependent_unique_iff.mpr ha
  have h₂ : LinearIndependent ℤ (fun _ : Unit => b) := linearIndependent_unique_iff.mpr hb
  exact (h₁.tmul_of_isDomain h₂).ne_zero ((), ())

/-- If a finite-type integer algebra has at most one point in every finite field,
a zero product forces the corresponding pure tensor into the nilradical. -/
theorem tmul_nilpotent_of_unique_finite_points (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (unique : ∀ (K : Type) [Field K] [Finite K], Subsingleton (A →+* K))
    {a b : A} (hab : a * b = 0) : IsNilpotent (a ⊗ₜ[ℤ] b) := by
  let T := A ⊗[ℤ] A
  let tensorFG : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℤ A) (inferInstance : Algebra.FiniteType A T)
  let : IsJacobsonRing ℤ := ProfiniteDomain.Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := ℤ) (B := T)
  have hj : a ⊗ₜ[ℤ] b ∈ (⊥ : Ideal T).jacobson := by
    apply Ideal.mem_sInf.mpr
    rintro I ⟨_, hI⟩
    let m : MaximalSpectrum T := ⟨I, hI⟩
    let : I.IsMaximal := hI
    letI := Ideal.Quotient.field I
    let : Finite (T ⧸ I) :=
      @ProfiniteDomain.Arithmetic.finite_closed_residue T _ (canonicalIntFiniteType tensorFG) m
    let q := Ideal.Quotient.mk I
    let f : A →+* (T ⧸ I) := q.comp Algebra.TensorProduct.includeLeftRingHom
    let g : A →+* (T ⧸ I) := q.comp (Algebra.TensorProduct.includeRight :
      A →ₐ[ℤ] A ⊗[ℤ] A).toRingHom
    have hfg : f = g := (unique (T ⧸ I)).elim _ _
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (a ⊗ₜ[ℤ] b) = 0
    calc
      q (a ⊗ₜ[ℤ] b) = f a * g b := by
        change q (a ⊗ₜ[ℤ] b) = q (a ⊗ₜ[ℤ] (1 : A)) * q ((1 : A) ⊗ₜ[ℤ] b)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = f (a * b) := by rw [← hfg, map_mul]
      _ = 0 := by rw [hab, map_zero]
  rw [← Ideal.radical_eq_jacobson] at hj
  obtain ⟨n, hn⟩ := hj
  exact ⟨n, hn⟩

/-- A reduced, nonzero, torsion-free finite-type integer algebra with at most one
point over each finite field is a domain. -/
theorem domain_of_unique_finite_points (A : Type) [CommRing A] [Nontrivial A]
    [Algebra.FiniteType ℤ A] [IsReduced A] [Module.IsTorsionFree ℤ A]
    (unique : ∀ (K : Type) [Field K] [Finite K], Subsingleton (A →+* K)) : IsDomain A := by
  let : NoZeroDivisors A := by
    constructor
    intro a b hab
    by_contra! h
    obtain ⟨n, hn⟩ := tmul_nilpotent_of_unique_finite_points A unique hab
    rw [Algebra.TensorProduct.tmul_pow] at hn
    exact int_tmul_ne_zero (fun hpow => h.1 (IsNilpotent.eq_zero ⟨n, hpow⟩))
      (fun hpow => h.2 (IsNilpotent.eq_zero ⟨n, hpow⟩)) hn
  exact NoZeroDivisors.to_isDomain A

end ProfiniteDomain.IntegerCompletion
