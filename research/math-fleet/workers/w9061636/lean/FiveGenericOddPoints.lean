import FiveOddDomain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

def scalar {k:Type*} [CommRing k] (P:k[X]) : k→+*doubleCover P :=
  (algebraMap k[X] (doubleCover P)).comp C
def xcoord {k:Type*} [CommRing k] (P:k[X]) : doubleCover P:=algebraMap k[X] _ X
def ycoord {k:Type*} [CommRing k] (P:k[X]) : doubleCover P:=QuadraticAlgebra.omega

def evalPoint {k:Type*} [CommRing k] (P:k[X]) (u v:k) (rel:v^2=P.eval u) : doubleCover P→+*k where
  toFun z:=z.re.eval u+z.im.eval u*v
  map_zero':=by simp
  map_one':=by
    change (1 : k[X]).eval u + (0 : k[X]).eval u * v = 1
    simp
  map_add' a b:=by simp;ring
  map_mul' a b:=by
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    linear_combination -(a.im.eval u*b.im.eval u)*rel

def pointIdeal {k:Type*} [CommRing k] (P:k[X]) (u v:k) : Ideal (doubleCover P):=
  Ideal.span {ycoord P-scalar P v} ⊔ Ideal.span {xcoord P-scalar P u}

theorem point_kernel {k:Type*} [CommRing k] (P:k[X]) (u v:k) (rel:v^2=P.eval u) :
    pointIdeal P u v=RingHom.ker (evalPoint P u v rel) := by
  let a:=algebraMap k[X] (doubleCover P)
  let s:=scalar P
  let J:=pointIdeal P u v
  have ht:xcoord P-s u∈J:=Submodule.mem_sup_right (Ideal.subset_span rfl)
  have hy:ycoord P-s v∈J:=Submodule.mem_sup_left (Ideal.subset_span rfl)
  have diff (F:k[X]):a F-s (F.eval u)∈J:=by
    obtain ⟨Q,hQ⟩:=(Polynomial.dvd_iff_isRoot.mpr (show (F-C (F.eval u)).IsRoot u by simp [Polynomial.IsRoot]))
    change a F-a (C (F.eval u))∈J
    rw [←map_sub,hQ,map_mul,map_sub]
    exact J.mul_mem_right _ ht
  apply le_antisymm
  · apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr
    · change evalPoint P u v rel (ycoord P-scalar P v)=0
      simp [evalPoint,ycoord,scalar]
    · change evalPoint P u v rel (xcoord P-scalar P u)=0
      simp [evalPoint,xcoord,scalar]
  · intro z hz
    change evalPoint P u v rel z=0 at hz
    have dec:z=a z.re+a z.im*ycoord P:=by
      apply QuadraticAlgebra.ext <;> simp [a,ycoord,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    have hz':z-s (evalPoint P u v rel z)∈J:=by
      change z-s (z.re.eval u+z.im.eval u*v)∈J
      rw [map_add,map_mul]
      have H:=J.add_mem (diff z.re) (J.add_mem (J.mul_mem_right (ycoord P) (diff z.im))
        (J.mul_mem_left (s (z.im.eval u)) hy))
      convert H using 1
      nth_rw 1 [dec]
      ring
    simpa [hz] using hz'

theorem point_maximal {k:Type*} [Field k] (P:k[X]) (u v:k) (rel:v^2=P.eval u) :
    (pointIdeal P u v).IsMaximal := by
  rw [point_kernel P u v rel]
  exact RingHom.ker_isMaximal_of_surjective _ (fun b=>⟨scalar P b,by simp [evalPoint,scalar]⟩)

/-- Every geometric affine maximal ideal of an arbitrary odd double
cover over an algebraically closed field is its evaluation ideal. -/
theorem maximal_is_point {k:Type*} [Field k] [IsAlgClosed k] (P:k[X]) (M:Ideal (doubleCover P))
    [hM:M.IsMaximal] : ∃u v:k,v^2=P.eval u ∧ M=pointIdeal P u v := by
  let a:=algebraMap k[X] (doubleCover P)
  have : IsScalarTower k k[X] (doubleCover P) := inferInstance
  have : Algebra.FiniteType k (doubleCover P):=Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k k[X]) inferInstance
  let : Field (doubleCover P ⧸ M):=Ideal.Quotient.field M
  have : Module.Finite k (doubleCover P ⧸ M):=finite_of_finite_type_of_isJacobsonRing k (doubleCover P ⧸ M)
  let q:=Ideal.Quotient.mk M
  let f:=q.comp (scalar P)
  have bij:Function.Bijective f:=IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=k) (K:=doubleCover P ⧸ M)
  obtain ⟨u,hu⟩:=bij.2 (q (xcoord P))
  obtain ⟨v,hv⟩:=bij.2 (q (ycoord P))
  have ev:q.comp a=f.comp (Polynomial.evalRingHom u):=by
    apply Polynomial.ringHom_ext
    · intro b;simp [a,f,scalar]
    · simpa [a,xcoord] using hu.symm
  have sq:(ycoord P)^2=a P:=by
    change (QuadraticAlgebra.omega:doubleCover P)^2=_
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk];rfl
  have rel:v^2=P.eval u:=by
    apply bij.1
    rw [map_pow,hv,←map_pow,sq]
    exact RingHom.congr_fun ev P
  have inc:pointIdeal P u v≤M:=by
    apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr <;> apply Ideal.Quotient.eq_zero_iff_mem.mp
    · simpa only [map_sub, q, f, RingHom.comp_apply] using sub_eq_zero.mpr hv.symm
    · simpa only [map_sub, q, f, RingHom.comp_apply] using sub_eq_zero.mpr hu.symm
  exact ⟨u,v,rel,((point_maximal P u v rel).eq_of_le hM.ne_top inc).symm⟩

#print axioms point_kernel
#print axioms maximal_is_point
end
end BealCM.FiveFibre.GeometricOdd
