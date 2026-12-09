import FivePointIdeal
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

open Polynomial

namespace BealCM.FiveFibre

theorem point_ideal_maximal {k : Type*} [Field k] (c u v : k) (h : v^2=u^5-u+c) :
    (pointIdeal c u v).IsMaximal := by
  rw [pointIdeal_eq_ker c u v h]
  exact RingHom.ker_isMaximal_of_surjective _ (fun a =>
    ⟨constantMap c a,eval_constant c u v h a⟩)

/-- On this actual affine quadratic coordinate ring every geometric maximal
ideal is one of the explicitly invertible horizontal point ideals. A maximal
residue is k by finite generation and Zariski's lemma. -/
theorem every_maximal_is_point {k : Type*} [Field k] [IsAlgClosed k]
    (c : k) (M : Ideal (CurveRing c)) [hM : M.IsMaximal] :
    ∃ u v : k, v^2=u^5-u+c ∧ M=pointIdeal c u v := by
  letI : Algebra k (CurveRing c) := (constantMap c).toAlgebra
  haveI : IsScalarTower k k[X] (CurveRing c) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.FiniteType k (CurveRing c) := Algebra.FiniteType.trans k k[X] (CurveRing c)
  letI : Field (CurveRing c ⧸ M) := Ideal.Quotient.field M
  haveI : Module.Finite k (CurveRing c ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing k (CurveRing c ⧸ M)
  let q := Ideal.Quotient.mk M
  let f := q.comp (constantMap c)
  have bij : Function.Bijective f :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=k) (K:=CurveRing c ⧸ M)
  obtain ⟨u,hu⟩ := bij.2 (q (fibreX c))
  obtain ⟨v,hv⟩ := bij.2 (q (fibreY c))
  have hp : v^2=u^5-u+c := by
    apply bij.1
    rw [map_pow,map_add,map_sub,map_pow,hu,hv]
    simpa only [map_pow,map_add,map_sub] using congrArg q (genuine_curve_equation c)
  have incl : pointIdeal c u v≤M := by
    apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr <;>
      apply Ideal.Quotient.eq_zero_iff_mem.mp
    · simpa [map_sub] using sub_eq_zero.mpr hv.symm
    · simpa [map_sub] using sub_eq_zero.mpr hu.symm
  exact ⟨u,v,hp,((point_ideal_maximal c u v hp).eq_of_le hM.ne_top incl).symm⟩

#print axioms point_ideal_maximal
#print axioms every_maximal_is_point
end BealCM.FiveFibre
