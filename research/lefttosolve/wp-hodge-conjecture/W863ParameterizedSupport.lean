import W863HomogeneousDetectors
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

/-! A finite-type coordinate algebra that embeds in an algebra of bounded
transcendence degree has bounded Krull dimension. For a homogeneous cone,
this bounds the height at its vertex and gives the registered linear
hyperplanes detecting its projective locus. -/

namespace W863ParameterizedSupport

open OMA.S_wp_hodge_conjecture
open W863ConeLines W863ConeVertex W863HomogeneousDetectors

/-- Noether normalization produces a polynomial algebra whose prime chains
bound those of `B`. Its independent variables remain independent in `T`. -/
theorem dimension_le_of_embedding {B T : Type*} [CommRing B] [CommRing T]
    [Nontrivial T] [Algebra ℂ B] [Algebra ℂ T] [Algebra.FiniteType ℂ B]
    {q : ℕ} (embed : B →ₐ[ℂ] T) (inj : Function.Injective embed)
    (bound : Algebra.trdeg ℂ T ≤ (q : Cardinal)) :
    ringKrullDim B ≤ (q : WithBot ℕ∞) := by
  letI : Nontrivial B := RingHom.domain_nontrivial embed.toRingHom
  obtain ⟨s, g, hg, integral⟩ := exists_integral_inj_algHom_of_fg ℂ B
  have independent : (s : Cardinal) ≤ Algebra.trdeg ℂ T := by
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast,
      Cardinal.nat_le_lift_iff] using
      lift_trdeg_le_of_injective (embed.comp g) (inj.comp hg)
  have hs : s ≤ q := by exact_mod_cast independent.trans bound
  letI : Algebra (MvPolynomial (Fin s) ℂ) B := g.toRingHom.toAlgebra
  letI : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) B := ⟨integral⟩
  have contraction : ringKrullDim B ≤ ringKrullDim (MvPolynomial (Fin s) ℂ) :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap g.toRingHom) (by
      intro I J h
      exact Ideal.IsIntegral.comap_lt_comap (R := MvPolynomial (Fin s) ℂ)
        (show I.asIdeal < J.asIdeal from h))
  calc
    ringKrullDim B ≤ ringKrullDim (MvPolynomial (Fin s) ℂ) := contraction
    _ = (s : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        Nat.card_fin, zero_add]
    _ ≤ (q : WithBot ℕ∞) := by exact_mod_cast hs

/-- The cone on a nonempty projective locus contains the origin, so its
vertex is a prime in the homogeneous coordinate quotient. -/
theorem vertex_height_le_of_embedding {n q : ℕ} {P : Set (Poly n)}
    {Y : Set (HSpace n)} (pres : Presents P Y) (nonempty : Y.Nonempty)
    {T : Type*} [CommRing T] [Nontrivial T] [Algebra ℂ T]
    (embed : (Poly n ⧸ Ideal.span P) →ₐ[ℂ] T) (inj : Function.Injective embed)
    (bound : Algebra.trdeg ℂ T ≤ (q : Cardinal)) :
    (vertex (Ideal.span P)).height ≤ (q : ℕ∞) := by
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨z, _, _, atPoint⟩ := (pres.2 x).mp hx
  have origin (f : Poly n) (hf : f ∈ Ideal.span P) : MvPolynomial.eval 0 f = 0 := by
    have vanish : restrictLine z f = 0 := span_on_line P pres.1 z atPoint hf
    simpa only [zero_smul, vanish, Polynomial.eval_zero] using (eval_line z 0 f).symm
  letI : (vertex (Ideal.span P)).IsPrime := vertex_prime (Ideal.span P) origin
  have height := (Ideal.height_le_ringKrullDim_of_isPrime (I := vertex (Ideal.span P))).trans
    (dimension_le_of_embedding embed inj bound)
  exact WithBot.coe_le_coe.mp (by simpa only [WithBot.coe_natCast] using height)

/-- A cone presentation with at most `j+1` independent parameters gives
`j+1` linear forms with no common projective zero. -/
theorem smallSupport_of_embedding {n j : ℕ} {P : Set (Poly n)} {Y : Set (HSpace n)}
    (pres : Presents P Y) (nonempty : Y.Nonempty)
    {T : Type*} [CommRing T] [Nontrivial T] [Algebra ℂ T]
    (embed : (Poly n ⧸ Ideal.span P) →ₐ[ℂ] T) (inj : Function.Injective embed)
    (bound : Algebra.trdeg ℂ T ≤ ((j+1 : ℕ) : Cardinal)) :
    SmallSupport n j Y :=
  (smallSupport_iff_height pres nonempty).mpr
    (vertex_height_le_of_embedding pres nonempty embed inj bound)

/-- The affine simplex parameters together with one cone scaling parameter
give exactly the bound needed for the polynomial parameter case. -/
theorem smallSupport_of_polynomial_parameters {n j : ℕ} {P : Set (Poly n)}
    {Y : Set (HSpace n)} (pres : Presents P Y) (nonempty : Y.Nonempty)
    (embed : (Poly n ⧸ Ideal.span P) →ₐ[ℂ] MvPolynomial (Fin (j+1)) ℂ)
    (inj : Function.Injective embed) : SmallSupport n j Y := by
  apply smallSupport_of_embedding pres nonempty embed inj
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast, le_refl]

end W863ParameterizedSupport
