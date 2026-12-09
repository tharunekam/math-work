import Mathlib

namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- A normalized linear retraction descends integral closedness. An
integral fraction in the smaller ring is an element of the larger ring,
and the retraction clears its denominator in the smaller ring. -/
theorem normal_of_linear_retraction {R S : Type*}
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [IsIntegrallyClosed S]
    (projection : S →ₗ[R] R) (one : projection 1 = 1) :
    IsIntegrallyClosed R := by
  have retract (a : R) : projection (algebraMap R S a) = a := by
    calc
      projection (algebraMap R S a) = projection (a • (1 : S)) := by
        rw [Algebra.smul_def, mul_one]
      _ = a • projection 1 := projection.map_smul a 1
      _ = a := by rw [one]; simp
  have injective : Function.Injective (algebraMap R S) := by
    intro a b equation
    simpa only [retract] using congrArg projection equation
  have : IsScalarTower R S (FractionRing S) := inferInstance
  let g : R →ₐ[R] FractionRing S := Algebra.ofId R (FractionRing S)
  have ginjective : Function.Injective g := by
    change Function.Injective (algebraMap R (FractionRing S))
    rw [IsScalarTower.algebraMap_eq R S (FractionRing S)]
    exact (IsFractionRing.injective S (FractionRing S)).comp injective
  let lift : FractionRing R →ₐ[R] FractionRing S :=
    IsFractionRing.liftAlgHom (g := g) ginjective
  apply (isIntegrallyClosed_iff (FractionRing R)).mpr
  intro x integral
  obtain ⟨s, equation⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (R := S) ((integral.map lift).tower_top)
  obtain ⟨a, b, regular, fraction⟩ := IsFractionRing.div_surjective R x
  have bnonzero : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp regular
  have bfield : algebraMap R (FractionRing R) b ≠ 0 := by
    intro zero
    apply bnonzero
    exact IsFractionRing.injective R (FractionRing R) (by simpa using zero)
  have cleared : algebraMap R (FractionRing R) b * x =
      algebraMap R (FractionRing R) a := by
    rw [← fraction]
    field_simp [bfield]
  have in_extension : algebraMap R S b * s = algebraMap R S a := by
    apply IsFractionRing.injective S (FractionRing S)
    calc
      algebraMap S (FractionRing S) (algebraMap R S b * s) =
          algebraMap R (FractionRing S) b * lift x := by
        rw [map_mul, equation, ← IsScalarTower.algebraMap_apply R S (FractionRing S)]
      _ = lift (algebraMap R (FractionRing R) b * x) := by
        rw [map_mul, lift.commutes]
      _ = algebraMap R (FractionRing S) a := by
        rw [cleared, lift.commutes]
      _ = algebraMap S (FractionRing S) (algebraMap R S a) :=
        IsScalarTower.algebraMap_apply R S (FractionRing S) a
  have in_base : b * projection s = a := by
    calc
      b * projection s = projection (algebraMap R S b * s) := by
        simpa only [Algebra.smul_def, Algebra.algebraMap_self_apply] using
          (projection.map_smul b s).symm
      _ = projection (algebraMap R S a) := congrArg projection in_extension
      _ = a := retract a
  refine ⟨projection s, ?_⟩
  rw [← fraction]
  apply (eq_div_iff bfield).mpr
  rw [← map_mul, mul_comm, in_base]

#print axioms normal_of_linear_retraction
end
end BealCM.FiveFibre.Normalization
