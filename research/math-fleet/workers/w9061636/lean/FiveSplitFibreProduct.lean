import FiveUnitDiscriminantNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Polynomial.RingDivision

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

/-- A reduced split quadratic fibre factors the actual extended base
ideal as the product of its two evaluation kernels. -/
theorem adjoin_root_split_fibre_product
    {R k : Type*} [CommRing R] [Field k]
    (q : R →+* k) (surjective : Function.Surjective q)
    (f : R[X]) (a b : k) (distinct : a ≠ b)
    (split : f.map q = (X - C a) * (X - C b))
    (root_a : f.eval₂ q a = 0) (root_b : f.eval₂ q b = 0) :
    (RingHom.ker q).map (AdjoinRoot.of f) =
      RingHom.ker (AdjoinRoot.lift q a root_a) *
        RingHom.ker (AdjoinRoot.lift q b root_b) := by
  let e₀ := AdjoinRoot.lift q a root_a
  let e₁ := AdjoinRoot.lift q b root_b
  have surjective_a : Function.Surjective e₀ := by
    intro z
    obtain ⟨r, value⟩ := surjective z
    refine ⟨AdjoinRoot.of f r, ?_⟩
    simpa only [e₀, AdjoinRoot.lift_of] using value
  have surjective_b : Function.Surjective e₁ := by
    intro z
    obtain ⟨r, value⟩ := surjective z
    refine ⟨AdjoinRoot.of f r, ?_⟩
    simpa only [e₁, AdjoinRoot.lift_of] using value
  have : (RingHom.ker e₀).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective e₀ surjective_a
  have : (RingHom.ker e₁).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective e₁ surjective_b
  have different : RingHom.ker e₀ ≠ RingHom.ker e₁ := by
    intro equal
    obtain ⟨r, value⟩ := surjective a
    have member : AdjoinRoot.root f - AdjoinRoot.of f r ∈ RingHom.ker e₀ := by
      change e₀ (AdjoinRoot.root f - AdjoinRoot.of f r) = 0
      simp only [e₀, _root_.map_sub, AdjoinRoot.lift_root, AdjoinRoot.lift_of,
        value, sub_self]
    rw [equal] at member
    change e₁ (AdjoinRoot.root f - AdjoinRoot.of f r) = 0 at member
    simp only [e₁, _root_.map_sub, AdjoinRoot.lift_root, AdjoinRoot.lift_of,
      value] at member
    exact distinct (sub_eq_zero.mp member).symm
  change (RingHom.ker q).map (AdjoinRoot.of f) =
    RingHom.ker e₀ * RingHom.ker e₁
  rw [Ideal.mul_eq_inf_of_coprime
    (Ideal.isCoprime_iff_sup_eq.mp (Ideal.isCoprime_of_isMaximal different))]
  apply le_antisymm
  · apply le_inf
    · apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change e₀ (AdjoinRoot.of f r) = 0
      simpa only [e₀, AdjoinRoot.lift_of] using hr
    · apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change e₁ (AdjoinRoot.of f r) = 0
      simpa only [e₁, AdjoinRoot.lift_of] using hr
  · intro z hz
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    have vanishes_a : (p.map q).eval a = 0 := by
      have member := hz.1
      change e₀ (AdjoinRoot.mk f p) = 0 at member
      simpa only [e₀, AdjoinRoot.lift_mk, eval_map] using member
    have vanishes_b : (p.map q).eval b = 0 := by
      have member := hz.2
      change e₁ (AdjoinRoot.mk f p) = 0 at member
      simpa only [e₁, AdjoinRoot.lift_mk, eval_map] using member
    have coprime : IsCoprime (X - C a) (X - C b) :=
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr distinct))
    have divides : f.map q ∣ p.map q := by
      rw [split]
      exact coprime.mul_dvd
        (dvd_iff_isRoot.mpr vanishes_a) (dvd_iff_isRoot.mpr vanishes_b)
    obtain ⟨h, quotient⟩ := divides
    obtain ⟨hR, rfl⟩ := Polynomial.map_surjective q surjective h
    have residue_zero : (p - f * hR).map q = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, quotient, sub_self]
    have remainder_member :
        p - f * hR ∈ (RingHom.ker q).map (C : R →+* R[X]) := by
      rw [← Polynomial.ker_mapRingHom q]
      exact residue_zero
    have image_member := Ideal.mem_map_of_mem (AdjoinRoot.mk f) remainder_member
    rw [Ideal.map_map] at image_member
    change AdjoinRoot.mk f (p - f * hR) ∈
      (RingHom.ker q).map (AdjoinRoot.of f) at image_member
    simpa only [_root_.map_sub, _root_.map_mul,
      AdjoinRoot.mk_self, zero_mul, sub_zero] using image_member

/-- The same exact ideal factorization holds inside the actual
integral closure through the unit-discriminant presentation. Each
factor occurs once in the extended source-point ideal. -/
theorem normalization_split_fibre_product
    {R K L k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Field L] [Field k]
    [Algebra R K] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [IsFractionRing R K] [Algebra.IsSeparable K L]
    (B : PowerBasis K L) (integral : IsIntegral R B.gen)
    (d : Rˣ) (discriminant : Algebra.discr K B.basis = algebraMap R K (d : R))
    (q : R →+* k) (surjective : Function.Surjective q)
    (a b : k) (distinct : a ≠ b)
    (split : (minpoly R B.gen).map q = (X - C a) * (X - C b))
    (root_a : (minpoly R B.gen).eval₂ q a = 0)
    (root_b : (minpoly R B.gen).eval₂ q b = 0) :
    (RingHom.ker q).map (algebraMap R (integralClosure R L)) =
      RingHom.ker (normalizationFibreEvaluation B integral d discriminant q a root_a) *
        RingHom.ker (normalizationFibreEvaluation B integral d discriminant q b root_b) := by
  let e := unitDiscriminantNormalizationEquiv B integral d discriminant
  have coefficients :
      e.toRingHom.comp (AdjoinRoot.of (minpoly R B.gen)) =
        algebraMap R (integralClosure R L) := by
    ext r
    exact e.commutes r
  have product := congrArg (Ideal.map e.toRingHom)
    (adjoin_root_split_fibre_product q surjective (minpoly R B.gen)
      a b distinct split root_a root_b)
  rw [Ideal.map_map, coefficients, Ideal.map_mul] at product
  rw [Ideal.map_comap_of_equiv e.toRingEquiv,
    Ideal.map_comap_of_equiv e.toRingEquiv, RingHom.comap_ker, RingHom.comap_ker] at product
  exact product

#print axioms adjoin_root_split_fibre_product
#print axioms normalization_split_fibre_product

end
end BealCM.FiveFibre.ProjectiveCorrespondence
