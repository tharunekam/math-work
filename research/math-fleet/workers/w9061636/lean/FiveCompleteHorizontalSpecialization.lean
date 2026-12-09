import FiveGenericPowerDescent
import FiveGenericTorsionPrincipal
import Mathlib.RingTheory.LocalRing.Quotient

open Polynomial
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower FormalPicard

/-- A genuine generic principal-power relation with principal closed
specialization has an integral power root. All vertical normalization
and bounded algebraization steps are derived from the horizontal pair. -/
theorem generic_torsion_root_of_closed_principality {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (π : R) (irreducible : Irreducible π)
    [IsAdicComplete (Ideal.span ({π} : Set R)) R]
    (P H : R[X]) (monic : P.Monic) (degree : P.natDegree = 5) (horizontal : H.Monic)
    (I : Ideal (doubleCover P))
    (pair : I * I.map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) H})
    (m : ℕ) (order_unit : IsUnit (m + 1 : R))
    (z : doubleCover (P.map (algebraMap R K))) (nonzero : z ≠ 0)
    (generic : (I.map (doubleCoverMap (algebraMap R K) P
      (P.map (algebraMap R K)) rfl)) ^ (m + 1) = Ideal.span {z})
    (h : doubleCover (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))))
    (h_nonzero : h ≠ 0)
    (closed : I.map (doubleCoverMap (Ideal.Quotient.mk (Ideal.span ({π} : Set R))) P
      (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))) rfl) = Ideal.span {h}) :
    ∃ G : doubleCover P, I ^ (m + 1) = Ideal.span {G ^ (m + 1)} := by
  let J := Ideal.span ({π} : Set R)
  let q := Ideal.Quotient.mk J
  haveI : J.IsMaximal := by
    dsimp [J]
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp irreducible]
    infer_instance
  letI : Field (R ⧸ J) := Ideal.Quotient.field J
  haveI : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  obtain ⟨g, _, relation⟩ := horizontal_integral_power_generator π irreducible P H
    monic degree horizontal I (I.map (starRingEnd (doubleCover P)))
    pair (m + 1) z nonzero generic
  exact integral_root_of_closed_principality q Ideal.Quotient.mk_surjective π
    irreducible.ne_zero Ideal.mk_ker P (P.map q) rfl degree
    ((monic.natDegree_map q).trans degree) m order_unit I g H horizontal
    relation pair h h_nonzero closed

/-- The actual generic horizontal class is trivial whenever its
prime-to-residue-characteristic torsion relation and closed reduction
are principal. The target may be any Dedekind geometric base change. -/
theorem generic_torsion_principal_of_closed_principality {R K D : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing D] [IsDedekindDomain D]
    (π : R) (irreducible : Irreducible π)
    [IsAdicComplete (Ideal.span ({π} : Set R)) R]
    (P H : R[X]) (monic : P.Monic) (degree : P.natDegree = 5) (horizontal : H.Monic)
    (I : Ideal (doubleCover P))
    (pair : I * I.map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) H})
    (m : ℕ) (order_unit : IsUnit (m + 1 : R))
    (z : doubleCover (P.map (algebraMap R K))) (nonzero : z ≠ 0)
    (generic : (I.map (doubleCoverMap (algebraMap R K) P
      (P.map (algebraMap R K)) rfl)) ^ (m + 1) = Ideal.span {z})
    (h : doubleCover (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))))
    (h_nonzero : h ≠ 0)
    (closed : I.map (doubleCoverMap (Ideal.Quotient.mk (Ideal.span ({π} : Set R))) P
      (P.map (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))) rfl) = Ideal.span {h})
    (f : doubleCover P →+* D) :
    ∃ a : D, I.map f = Ideal.span {a} := by
  obtain ⟨G, equation⟩ := generic_torsion_root_of_closed_principality π irreducible P H
    monic degree horizontal I pair m order_unit z nonzero generic h h_nonzero closed
  refine ⟨f G, dedekind_ideal_power_cancel _ _ m ?_⟩
  rw [← Ideal.map_pow, equation, Ideal.map_span, Set.image_singleton, map_pow,
    Ideal.span_singleton_pow]

#print axioms generic_torsion_root_of_closed_principality
#print axioms generic_torsion_principal_of_closed_principality
end
end BealCM.FiveFibre.OddPole
