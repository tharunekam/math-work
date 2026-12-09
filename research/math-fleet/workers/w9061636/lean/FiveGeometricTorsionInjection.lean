import FiveGeometricOpenMap
import FiveGeometricAffineTorsionKernel
import FiveOddTorsionLocalization

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen OddPole LocalizedTorsion

variable {R K Ωg Ωc : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Finite (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg] [IsAlgClosed Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc] [CharP Ωc 5]
    [Algebra.IsAlgebraic (IsLocalRing.ResidueField R) Ωc]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap K Ωg).comp (algebraMap R K))))]
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
        (IsLocalRing.residue R))))]

/-- The actual common-open specialization has trivial kernel on
odd horizontal torsion of order invertible in the complete base ring. -/
theorem geometric_open_specialization_torsion_kernel
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (p : ℕ) (order_unit : IsUnit (p : R)) (odd : Odd p)
    (x : geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model)
    (torsion : x ^ p = 1)
    (zero : geometricOpenSpecialization P monic degree model x = 1) : x = 1 := by
  let f := (algebraMap K Ωg).comp (algebraMap R K)
  let q := (algebraMap (IsLocalRing.ResidueField R) Ωc).comp (IsLocalRing.residue R)
  have model_q : P.map q = X ^ 5 - X := geometric_residue_model P model
  let family := goodHorizontalRepresentative P q model_q f x
  have represents : family.toClass f = x.val :=
    good_horizontal_representative_class P q model_q f x
  have source_power : (family.toClass f) ^ p = 1 := by
    rw [represents]
    exact congrArg Subtype.val torsion
  have reduced_power : (family.toClass q) ^ p = 1 := by
    calc
      (family.toClass q) ^ p =
          (geometricHorizontalSpecialization P monic degree model x) ^ p := by
        rw [geometric_horizontal_specialization_apply P monic degree model x family represents]
      _ = geometricHorizontalSpecialization P monic degree model (x ^ p) :=
        (map_pow _ x p).symm
      _ = 1 := by rw [torsion, map_one]
  have generic_power := (point_product_class_power_iff (P.map f)
    (fun j => f (family.abscissae j)) (fun j => f (family.ordinates j)) p).mp source_power
  have closed_power := (point_product_class_power_iff (P.map q)
    (fun j => q (family.abscissae j)) (fun j => q (family.ordinates j)) p).mp reduced_power
  let I := ∏ j, pointIdeal (branchPolynomial (0 : Ωc))
    (q (family.abscissae j)) (q (family.ordinates j))
  have closed_power' : (I ^ p).IsPrincipal := by
    simpa only [I, model_q, branchPolynomial, map_zero, add_zero] using closed_power
  have closed_open := (geometric_open_specialization_one_iff
    P monic degree model x family represents).mp zero
  have : IsDedekindDomain (closedOpen Ωc) := closed_open_dedekind_of_char_five Ωc
  have : Module.IsTorsionFree (CurveRing (0 : Ωc)) (closedOpen Ωc) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (closed_curve_map_injective Ωc)
  obtain ⟨two, distinct, branch_factor⟩ := characteristic_five_branch_data Ωc
  have branch_factor' : branchPolynomial (0 : Ωc) =
      ∏ j : Fin 5, X - C (j.val : Ωc) := by
    simpa only [branchPolynomial, map_zero, add_zero] using branch_factor
  have nonzero : I ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => point_ideal_nonzero _ _ _)
  have closed_full := split_odd_ideal_principal_of_localized_principal
    (S := closedOpen Ωc) (branchPolynomial (0 : Ωc)) two
    (fun j : Fin 5 => (j.val : Ωc)) distinct branch_factor'
    p odd I nonzero closed_power' closed_open
  have generic_full := geometric_horizontal_torsion_kernel
    (K := K) (Ωg := Ωg) (Ωc := Ωc)
    P monic degree model roots factor family.abscissae family.ordinates family.onCurve
    p order_unit odd
    (by simpa only [Polynomial.map_map, RingHom.comp_apply] using generic_power)
    closed_full
  have source_one : family.toClass f = 1 :=
    (point_product_class_one_iff _ _ _).mpr
      (by simpa only [Polynomial.map_map, RingHom.comp_apply] using generic_full)
  exact Subtype.ext (represents.symm.trans source_one)

/-- The actual torsion specialization lands in the actual torsion
subgroup of the concrete closed common-open class group. -/
def geometricTorsionSpecialization (p : ℕ) :
    powerTorsion
      (geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model) p →*
    powerTorsion (ClassGroup (closedOpen Ωc)) p :=
  torsionMap (geometricOpenSpecialization P monic degree model) p

theorem geometric_torsion_specialization_injective
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (p : ℕ) (order_unit : IsUnit (p : R)) (odd : Odd p) :
    Function.Injective (geometricTorsionSpecialization
      (K := K) (Ωg := Ωg) (Ωc := Ωc) P monic degree model p) := by
  intro x y equal
  let z := x.val / y.val
  have torsion : z ^ p = 1 := by
    simp only [z, div_pow, x.property, y.property, div_self]
  have same :
      geometricOpenSpecialization P monic degree model x.val =
        geometricOpenSpecialization P monic degree model y.val :=
    congrArg Subtype.val equal
  have zero : geometricOpenSpecialization P monic degree model z = 1 := by
    simp only [z, map_div, same, div_self]
  have one := geometric_open_specialization_torsion_kernel
    P monic degree model roots factor p order_unit odd z torsion zero
  exact Subtype.ext (div_eq_one.mp one)

#print axioms geometric_open_specialization_torsion_kernel
#print axioms geometricTorsionSpecialization
#print axioms geometric_torsion_specialization_injective

end
end BealCM.FiveFibre.GeometricOdd
