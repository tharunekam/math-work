import FiveOpenTorsionPower

open Polynomial
open scoped BigOperators nonZeroDivisors
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower FormalPicard GeometricOdd LocalizedTorsion

/-- Prime-to-residue-characteristic odd torsion on the actual generic
ordinate open has injective horizontal specialization. Squaring removes
the two-torsion ambiguity of the affine branch localization. -/
theorem common_open_torsion_principal_of_closed_principality {R K G S : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing G] [IsDedekindDomain G] [CommRing S] [IsDedekindDomain S]
    (π : R) (irreducible : Irreducible π)
    [IsAdicComplete (Ideal.span ({π} : Set R)) R]
    (P H : R[X]) (monic : P.Monic) (degree : P.natDegree = 5) (horizontal : H.Monic)
    (I : Ideal (doubleCover P))
    (pair : I * I.map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) H})
    (m : ℕ) (order_unit : IsUnit (m + 1 : R)) (odd : Odd (m + 1))
    [IsDedekindDomain (doubleCover (P.map (algebraMap R K)))]
    [Algebra (doubleCover (P.map (algebraMap R K))) G]
    [Module.IsTorsionFree (doubleCover (P.map (algebraMap R K))) G]
    [IsLocalization.Away (ycoord (P.map (algebraMap R K))) G]
    (generic_roots : Fin 5 → K) (generic_distinct : Function.Injective generic_roots)
    (generic_factor : P.map (algebraMap R K) =
      ∏ j : Fin 5, X - C (generic_roots j))
    (generic_nonzero : I.map (doubleCoverMap (algebraMap R K) P
      (P.map (algebraMap R K)) rfl) ≠ ⊥)
    (generic_power : (((I.map (doubleCoverMap (algebraMap R K) P
      (P.map (algebraMap R K)) rfl)).map
      (algebraMap (doubleCover (P.map (algebraMap R K))) G)) ^ (m + 1)).IsPrincipal)
    (two : (2 : R ⧸ Ideal.span ({π} : Set R)) ≠ 0)
    (closed_roots : Fin 5 → R ⧸ Ideal.span ({π} : Set R))
    (closed_distinct : Function.Injective closed_roots)
    (closed_factor : P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R))) =
      ∏ j : Fin 5, X - C (closed_roots j))
    [Algebra (doubleCover (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R))))) S]
    [Module.IsTorsionFree
      (doubleCover (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R))))) S]
    [IsLocalization.Away
      (ycoord (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R))))) S]
    (closed_principal : ((I.map (doubleCoverMap
      (Ideal.Quotient.mk (Ideal.span ({π} : Set R))) P
      (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))) rfl)).map
      (algebraMap (doubleCover (P.map
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R))))) S)).IsPrincipal) :
    ((I.map (doubleCoverMap (algebraMap R K) P (P.map (algebraMap R K)) rfl)).map
      (algebraMap (doubleCover (P.map (algebraMap R K))) G)).IsPrincipal := by
  let PK := P.map (algebraMap R K)
  let D := doubleCover PK
  let changeCoefficients := doubleCoverMap (algebraMap R K) P PK rfl
  let Ig := I.map changeCoefficients
  let openMap := algebraMap D G
  let f := openMap.comp changeCoefficients
  have square_power : ((Ig ^ 2) ^ (m + 1)).IsPrincipal :=
    split_open_power_square_principal PK generic_roots generic_distinct generic_factor
      Ig generic_nonzero (m + 1) generic_power
  obtain ⟨z, generator⟩ := square_power
  have z_nonzero : z ≠ 0 := by
    intro zero
    have nonzero : (Ig ^ 2) ^ (m + 1) ≠ 0 :=
      pow_ne_zero (m + 1) (pow_ne_zero 2 generic_nonzero)
    apply nonzero
    rw [generator, zero]
    simp
  have squared_generic :
      ((I ^ 2).map changeCoefficients) ^ (m + 1) = Ideal.span {z} := by
    rw [Ideal.map_pow]
    exact generator
  have squared_closed : (((I ^ 2).map (doubleCoverMap
      (Ideal.Quotient.mk (Ideal.span ({π} : Set R))) P
      (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))) rfl)).map
      (algebraMap (doubleCover (P.map
        (Ideal.Quotient.mk (Ideal.span ({π} : Set R))))) S)).IsPrincipal := by
    rw [Ideal.map_pow, Ideal.map_pow]
    exact (Ideal.isPrincipalSubmonoid S).pow_mem closed_principal 2
  obtain ⟨a, generated⟩ :=
    generic_torsion_principal_of_open_closed_principality π irreducible P (H ^ 2)
      monic degree (horizontal.pow 2) (I ^ 2) (horizontal_pair_square P H I pair)
      m order_unit odd z z_nonzero squared_generic two closed_roots closed_distinct
      closed_factor squared_closed f
  have square_target : ((Ig.map openMap) ^ 2).IsPrincipal := by
    refine ⟨a, ?_⟩
    calc
      (Ig.map openMap) ^ 2 = (I ^ 2).map f := by
        simp only [Ig, f, Ideal.map_pow, Ideal.map_map]
      _ = Ideal.span {a} := generated
  have injective : Function.Injective openMap :=
    Module.isTorsionFree_iff_algebraMap_injective.mp
      (inferInstance : Module.IsTorsionFree D G)
  have nonzero : Ig.map openMap ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective injective).not.mpr generic_nonzero
  exact odd_ideal_principal_of_square_and_power (Ig.map openMap) nonzero
    (m + 1) odd square_target generic_power

#print axioms common_open_torsion_principal_of_closed_principality

end
end BealCM.FiveFibre.OddPole
