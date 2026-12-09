import FiveCoordinateRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maps

open Polynomial

namespace BealCM.FiveFibre

def evalPoint {k : Type*} [Field k] (c u v : k) (h : v^2=u^5-u+c) : CurveRing c →+* k where
  toFun s := s.re.eval u+s.im.eval u*v
  map_zero' := by simp
  map_one' := by simp
  map_add' s t := by simp; ring
  map_mul' s t := by
    simp [QuadraticAlgebra.mul_re,QuadraticAlgebra.mul_im,branchPolynomial]
    <;> linear_combination -(s.im.eval u*t.im.eval u)*h

def pointIdeal {k : Type*} [Field k] (c u v : k) : Ideal (CurveRing c) :=
  Ideal.span {fibreY c-constantMap c v} ⊔ Ideal.span {fibreX c-constantMap c u}

theorem eval_constant {k : Type*} [Field k] (c u v : k) (h : v^2=u^5-u+c) (a : k) :
    evalPoint c u v h (constantMap c a)=a := by simp [evalPoint,constantMap]

private theorem polynomial_difference_mem {k : Type*} [Field k] (c u v : k) (P : k[X]) :
    algebraMap k[X] (CurveRing c) P - constantMap c (P.eval u) ∈ pointIdeal c u v := by
  obtain ⟨q,hq⟩ : X-C u ∣ P-C (P.eval u) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot]
  have hx : fibreX c-constantMap c u∈pointIdeal c u v :=
    le_sup_right (Ideal.subset_span (Set.mem_singleton _))
  change algebraMap k[X] (CurveRing c) P -
    algebraMap k[X] (CurveRing c) (C (P.eval u)) ∈ _
  rw [←map_sub,hq,map_mul,map_sub]
  exact (pointIdeal c u v).mul_mem_right _ hx

theorem eval_difference_mem {k : Type*} [Field k] (c u v : k) (h : v^2=u^5-u+c)
    (s : CurveRing c) : s-constantMap c (evalPoint c u v h s)∈pointIdeal c u v := by
  let a := algebraMap k[X] (CurveRing c)
  let ι := constantMap c
  let J := pointIdeal c u v
  have decomp : s=a s.re+a s.im*fibreY c := by
    ext <;> simp [a,fibreY]
  have hy : fibreY c-ι v ∈ J := le_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have H := J.add_mem ((polynomial_difference_mem c u v s.re))
    (J.add_mem (J.mul_mem_right (fibreY c) (polynomial_difference_mem c u v s.im))
      (J.mul_mem_left (ι (s.im.eval u)) hy))
  change s-ι (s.re.eval u+s.im.eval u*v)∈J
  rw [map_add,map_mul]
  convert H using 1
  nth_rw 1 [decomp]
  ring

/-- The concrete point ideal is precisely evaluation's kernel. -/
theorem pointIdeal_eq_ker {k : Type*} [Field k] (c u v : k) (h : v^2=u^5-u+c) :
    pointIdeal c u v=RingHom.ker (evalPoint c u v h) := by
  apply le_antisymm
  · apply sup_le <;> apply Ideal.span_singleton_le_iff_mem.mpr
    · change evalPoint c u v h (fibreY c-constantMap c v)=0
      simp [evalPoint,fibreY,constantMap]
    · change evalPoint c u v h (fibreX c-constantMap c u)=0
      simp [evalPoint,fibreX,constantMap]
  · intro s hs
    change evalPoint c u v h s=0 at hs
    simpa [hs] using eval_difference_mem c u v h s

#print axioms evalPoint
#print axioms pointIdeal_eq_ker
end BealCM.FiveFibre
