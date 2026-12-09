import FiveCorrespondenceLocalNormalization
import FivePointLocalFibre
import Mathlib.RingTheory.DedekindDomain.Dvr

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd BealCM.RealCorrespondence
noncomputable section

/-- The source order is the actual local ring of the fixed-chart point.
The original Frey coordinate images and two distinct specialized roots
construct the actual normalization evaluations and the complete extension
of the original affine point ideal. -/
theorem point_local_correspondence_normalization
    {k : Type*} [Field k] [CharZero k]
    (P Q : k[X]) [IsDomain (doubleCover P)] [IsDedekindDomain (doubleCover Q)]
    (u v : k) (point : v ^ 2 = Q.eval u)
    [Algebra (pointLocalOrder Q u v point) (FractionRing (doubleCover P))]
    [IsFractionRing (pointLocalOrder Q u v point) (FractionRing (doubleCover P))]
    (parameter root : k)
    [Fact (Irreducible (functionCorrespondencePolynomial P parameter root))]
    (red : pointLocalOrder Q u v point →+* k)
    [IsLocalHom red] (surjective : Function.Surjective red)
    (evaluation : ∀ a,
      red (algebraMap (doubleCover Q) (pointLocalOrder Q u v point) a) =
        evalPoint Q u v point a)
    (coefficients : ∀ c : k,
      algebraMap (pointLocalOrder Q u v point) (FractionRing (doubleCover P))
        (algebraMap (doubleCover Q) (pointLocalOrder Q u v point) (scalar Q c)) =
          algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P c))
    (s₀ v₀ : pointLocalOrder Q u v point)
    (leading : (pointLocalOrder Q u v point)ˣ)
    (leading_value : (leading : pointLocalOrder Q u v point) = 4 * s₀ ^ 2)
    (source_x : algebraMap (pointLocalOrder Q u v point) (FractionRing (doubleCover P)) s₀ =
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P))
    (source_y : algebraMap (pointLocalOrder Q u v point) (FractionRing (doubleCover P)) v₀ =
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P))
    (z₀ z₁ : k) (distinct : z₀ ≠ z₁)
    (first : correspondence parameter root (red s₀) (red v₀) z₀ = 0)
    (second : correspondence parameter root (red s₀) (red v₀) z₁ = 0) :
    let R := pointLocalOrder Q u v point
    let F := FractionRing (doubleCover P)
    let q := functionCorrespondencePolynomial P parameter root
    let L := AdjoinRoot q
    let D := integralClosure R L
    let basis := AdjoinRoot.powerBasis (Fact.out : Irreducible q).ne_zero
    ∃ integral : IsIntegral R (AdjoinRoot.root q),
      ∃ d : Rˣ, Algebra.discr F basis.basis = algebraMap R F (d : R) ∧
      ∃ e₀ e₁ : D →+* k,
        Function.Surjective e₀ ∧ Function.Surjective e₁ ∧
        (∀ t, e₀ (algebraMap R D t) = red t) ∧
        (∀ t, e₁ (algebraMap R D t) = red t) ∧
        e₀ (⟨AdjoinRoot.root q, integral⟩ : D) = z₀ ∧
        e₁ (⟨AdjoinRoot.root q, integral⟩ : D) = z₁ ∧
        RingHom.ker e₀ ≠ RingHom.ker e₁ ∧
        (pointIdeal Q u v).map
            ((algebraMap R D).comp (algebraMap (doubleCover Q) R)) =
          RingHom.ker e₀ * RingHom.ker e₁ := by
  let R := pointLocalOrder Q u v point
  let F := FractionRing (doubleCover P)
  let q := functionCorrespondencePolynomial P parameter root
  let L := AdjoinRoot q
  let D := integralClosure R L
  letI : (pointIdeal Q u v).IsMaximal := point_maximal Q u v point
  haveI : IsDedekindDomain R :=
    IsLocalization.isDedekindDomain (doubleCover Q)
      (M := (pointIdeal Q u v).primeCompl)
      (pointIdeal Q u v).primeCompl_le_nonZeroDivisors R
  let localConstants := (algebraMap (doubleCover Q) R).comp (scalar Q)
  have residue_constants (c : k) : red (localConstants c) = c := by
    change red (algebraMap (doubleCover Q) R (scalar Q c)) = c
    rw [evaluation]
    simp [evalPoint, scalar]
  obtain ⟨integral, d, discriminant, e₀, e₁,
      surjective₀, surjective₁, base₀, base₁, root₀, root₁, different, split⟩ :=
    correspondence_local_normalization (R := R) P parameter root
      (localConstants parameter) (localConstants root) s₀ v₀ leading leading_value
      (coefficients parameter) (coefficients root) source_x source_y
      red surjective z₀ z₁ distinct
      (by simpa only [residue_constants] using first)
      (by simpa only [residue_constants] using second)
  refine ⟨integral, d, discriminant, e₀, e₁, surjective₀, surjective₁,
    base₀, base₁, root₀, root₁, different, ?_⟩
  exact point_local_normalization_source_fibre Q u v point red
    (algebraMap R D) e₀ e₁ split

#print axioms point_local_correspondence_normalization

end
end BealCM.FiveFibre.ProjectiveCorrespondence
