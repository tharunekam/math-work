import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- Finite generation of an integral order gives finite dimension of its
fraction field over the base fraction field. The finite spanning set is
obtained from the original order, using the actual fraction-ring span
theorem. -/
theorem finite_fraction_extension (R A K F : Type*)
    [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Field K] [Field F] [Algebra R A] [Module.Finite R A]
    [Algebra R K] [IsFractionRing R K]
    [Algebra R F] [Algebra A F] [IsFractionRing A F]
    [Algebra K F] [IsScalarTower R A F] [IsScalarTower R K F]
    (injective : Function.Injective (algebraMap R F)) :
    FiniteDimensional K F := by
  classical
  obtain ⟨s, spanning⟩ :=
    Module.Finite.iff_fg.mp (inferInstance : Module.Finite R A)
  have contains :
      (Ideal.span ({algebraMap A F 1} : Set F) : Set F) ⊆
        Submodule.span K (algebraMap A F '' (s : Set A)) :=
    IsFractionRing.ideal_span_singleton_map_subset (K := K) (L := F) R injective
      (a := (1 : A)) (b := (s : Set A)) (by
        rw [spanning]
        intro x _
        exact Submodule.mem_top)
  have full : Submodule.span K (algebraMap A F '' (s : Set A)) = ⊤ := by
    apply top_unique
    intro x _
    apply contains
    simp
  apply Module.Finite.iff_fg.mpr
  refine ⟨s.image (algebraMap A F), ?_⟩
  simpa only [Finset.coe_image] using full

/-- A map from a DVR to a domain is injective once its uniformizer
has nonzero image. -/
theorem dvr_map_injective {R A : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing A] [IsDomain A]
    (f : R →+* A) (π : R) (irreducible : Irreducible π) (nonzero : f π ≠ 0) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn irreducible
  have image_nonzero : f x ≠ 0 := by
    rw [hu, map_mul, map_pow]
    exact mul_ne_zero (u.isUnit.map f).ne_zero (pow_ne_zero n nonzero)
  exact image_nonzero hx

#print axioms finite_fraction_extension
#print axioms dvr_map_injective
end
end BealCM.FiveFibre.InertiaSupport
