import FiveCurveNormalDescent
import FiveSplitCurveLocalization
import FiveCompleteHorizontalSpecialization

open Polynomial
open scoped BigOperators nonZeroDivisors
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower FormalPicard GeometricOdd LocalizedTorsion

/-- For the actual split odd curve over its coefficient field, an
odd-torsion ideal that is principal on the ordinate-open set is
principal on the entire affine curve. -/
theorem split_odd_ideal_principal_of_localized_principal {k S : Type*}
    [Field k] [CommRing S] [IsDedekindDomain S]
    (P : k[X]) (two : (2 : k) ≠ 0)
    (E : Fin 5 → k) (distinct : Function.Injective E)
    (factor : P = ∏ j : Fin 5, X - C (E j))
    [Algebra (doubleCover P) S] [Module.IsTorsionFree (doubleCover P) S]
    [IsLocalization.Away (ycoord P) S]
    (p : ℕ) (odd : Odd p) (I : Ideal (doubleCover P)) (nonzero : I ≠ ⊥)
    (power : (I ^ p).IsPrincipal)
    (localized : (I.map (algebraMap (doubleCover P) S)).IsPrincipal) :
    I.IsPrincipal := by
  haveI : IsDedekindDomain (doubleCover P) := by
    rw [factor]
    exact split_odd_dedekind_over_field two E distinct
  let J : (Ideal (doubleCover P))⁰ :=
    ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr nonzero⟩
  have torsion : (ClassGroup.mk0 J) ^ p = 1 := by
    rw [← map_pow]
    exact (ClassGroup.mk0_eq_one_iff (J ^ p).property).mpr power
  have on_open : ClassGroup.extendedHom (doubleCover P) S (ClassGroup.mk0 J) = 1 := by
    rw [ClassGroup.extendedHom_mk0]
    exact (ClassGroup.mk0_eq_one_iff
      (ClassGroup.extendedIdeal (doubleCover P) S J).property).mpr localized
  exact (ClassGroup.mk0_eq_one_iff J.property).mp
    (split_curve_odd_class_trivial P E distinct factor S p odd _ torsion on_open)

/-- A genuine horizontal odd-order generic torsion relation becomes
principal on every Dedekind target when its closed restriction to the
common ordinate-open curve is principal. The complete affine
principality needed by algebraization is derived from the branch
localization kernel. -/
theorem generic_torsion_principal_of_open_closed_principality {R K D S : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing D] [IsDedekindDomain D] [CommRing S] [IsDedekindDomain S]
    (π : R) (irreducible : Irreducible π)
    [IsAdicComplete (Ideal.span ({π} : Set R)) R]
    (P H : R[X]) (monic : P.Monic) (degree : P.natDegree = 5) (horizontal : H.Monic)
    (I : Ideal (doubleCover P))
    (pair : I * I.map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) H})
    (m : ℕ) (order_unit : IsUnit (m + 1 : R)) (odd : Odd (m + 1))
    (z : doubleCover (P.map (algebraMap R K))) (nonzero : z ≠ 0)
    (generic : (I.map (doubleCoverMap (algebraMap R K) P
      (P.map (algebraMap R K)) rfl)) ^ (m + 1) = Ideal.span {z})
    (two : (2 : R ⧸ Ideal.span ({π} : Set R)) ≠ 0)
    (E : Fin 5 → R ⧸ Ideal.span ({π} : Set R)) (distinct : Function.Injective E)
    (factor : P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R))) =
      ∏ j : Fin 5, X - C (E j))
    [Algebra (doubleCover (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R))))) S]
    [Module.IsTorsionFree
      (doubleCover (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R))))) S]
    [IsLocalization.Away
      (ycoord (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R))))) S]
    (localized : ((I.map (doubleCoverMap
      (Ideal.Quotient.mk (Ideal.span ({π} : Set R))) P
      (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))) rfl)).map
      (algebraMap (doubleCover (P.map
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R))))) S)).IsPrincipal)
    (f : doubleCover P →+* D) :
    ∃ a : D, I.map f = Ideal.span {a} := by
  let J := Ideal.span ({π} : Set R)
  let q := Ideal.Quotient.mk J
  let B := doubleCover (P.map q)
  let red := doubleCoverMap q P (P.map q) rfl
  haveI : J.IsMaximal := by
    dsimp [J]
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp irreducible]
    infer_instance
  letI : Field (R ⧸ J) := Ideal.Quotient.field J
  obtain ⟨g, primitive, relation⟩ := horizontal_integral_power_generator π irreducible P H
    monic degree horizontal I (I.map (starRingEnd (doubleCover P)))
    pair (m + 1) z nonzero generic
  have closed_power : (I.map red) ^ (m + 1) = Ideal.span {red g} := by
    rw [← Ideal.map_pow, relation, Ideal.map_span, Set.image_singleton]
  have closed_nonzero : I.map red ≠ ⊥ := by
    intro zero
    have bottom : Ideal.span {red g} = (⊥ : Ideal B) := by
      rw [← closed_power, zero]
      simp
    exact primitive (Ideal.span_singleton_eq_bot.mp bottom)
  have principal : (I.map red).IsPrincipal :=
    split_odd_ideal_principal_of_localized_principal (P.map q) two E distinct factor
      (S := S) (m + 1) odd (I.map red) closed_nonzero
      ⟨red g, closed_power⟩ localized
  obtain ⟨h, equation⟩ := principal
  have hnonzero : h ≠ 0 := by
    intro zero
    apply closed_nonzero
    rw [equation, zero]
    simp
  exact generic_torsion_principal_of_closed_principality π irreducible P H monic degree
    horizontal I pair m order_unit z nonzero generic h hnonzero equation f

#print axioms split_odd_ideal_principal_of_localized_principal
#print axioms generic_torsion_principal_of_open_closed_principality
end
end BealCM.FiveFibre.OddPole
