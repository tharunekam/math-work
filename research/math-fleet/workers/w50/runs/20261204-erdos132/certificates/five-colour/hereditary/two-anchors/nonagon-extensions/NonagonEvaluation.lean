import NonagonCandidateGraph
import Mathlib

namespace Erdos132.NonagonEvaluation
open NonagonCandidateGraph ComplexConjugate

/-- Evaluation in the actual complex plane. The irreducible ninth cyclotomic
polynomial supplies both faithfulness and multiplication. -/
noncomputable def value (z : ℂ) (x : Z9) : ℂ := (x.a:ℂ)+(x.b:ℂ)*z^1+(x.c:ℂ)*z^2+(x.d:ℂ)*z^3+(x.e:ℂ)*z^4+(x.f:ℂ)*z^5

theorem relation {z : ℂ} (hz : IsPrimitiveRoot z 9) : z^6+z^3+1=0 := by
  have nz : z^3-1≠0 := sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have product : (z^3-1)*(z^6+z^3+1)=0 := calc
    _=z^9-1 := by ring
    _=0 := by rw [hz.pow_eq_one,sub_self]
  exact (mul_eq_zero.mp product).resolve_left nz

private def coeff (x : Z9) : Fin 6→ℚ := ![(x.a:ℚ),(x.b:ℚ),(x.c:ℚ),(x.d:ℚ),(x.e:ℚ),(x.f:ℚ)]

private theorem sum_value (z : ℂ) (x : Z9) : ∑i : Fin 6,(coeff x i) • (z^i.val)=value z x := by
  simp [Fin.sum_univ_succ,coeff,value,Algebra.smul_def] <;> ring

theorem injective {z : ℂ} (hz : IsPrimitiveRoot z 9) : Function.Injective (value z) := by
  have deg : (minpoly ℚ z).natDegree=6 := by
    rw [←Polynomial.cyclotomic_eq_minpoly_rat hz (by decide),Polynomial.natDegree_cyclotomic]
    decide
  have independent : LinearIndependent ℚ (fun i : Fin 6=>z^i.val) := by
    have hold:=linearIndependent_pow (K:=ℚ) z
    rwa [deg] at hold
  intro x y same
  have sum : ∑i : Fin 6,(coeff x i-coeff y i) • z^i.val=0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,sum_value,same,sub_self]
  have all:=Fintype.linearIndependent_iff.mp independent (fun i=>coeff x i-coeff y i) sum
  have h0 : x.a=y.a := by
    have e:=sub_eq_zero.mp (all 0)
    change (x.a:ℚ)=(y.a:ℚ) at e
    exact_mod_cast e
  have h1 : x.b=y.b := by
    have e:=sub_eq_zero.mp (all 1)
    change (x.b:ℚ)=(y.b:ℚ) at e
    exact_mod_cast e
  have h2 : x.c=y.c := by
    have e:=sub_eq_zero.mp (all 2)
    change (x.c:ℚ)=(y.c:ℚ) at e
    exact_mod_cast e
  have h3 : x.d=y.d := by
    have e:=sub_eq_zero.mp (all 3)
    change (x.d:ℚ)=(y.d:ℚ) at e
    exact_mod_cast e
  have h4 : x.e=y.e := by
    have e:=sub_eq_zero.mp (all 4)
    change (x.e:ℚ)=(y.e:ℚ) at e
    exact_mod_cast e
  have h5 : x.f=y.f := by
    have e:=sub_eq_zero.mp (all 5)
    change (x.f:ℚ)=(y.f:ℚ) at e
    exact_mod_cast e
  cases x;cases y;simp_all

@[simp] theorem sub_value (z : ℂ) (x y : Z9) : value z (sub x y)=value z x-value z y := by
  simp [sub,value];ring

@[simp] theorem mul_value {z : ℂ} (hz : IsPrimitiveRoot z 9) (x y : Z9) :
    value z (mul x y)=value z x*value z y := by
  simp only [mul,value]
  push_cast
  linear_combination -(((x.b:ℂ)*(y.f:ℂ)+(x.c:ℂ)*(y.e:ℂ)+(x.d:ℂ)*(y.d:ℂ)+(x.e:ℂ)*(y.c:ℂ)+(x.f:ℂ)*(y.b:ℂ))*1+((x.c:ℂ)*(y.f:ℂ)+(x.d:ℂ)*(y.e:ℂ)+(x.e:ℂ)*(y.d:ℂ)+(x.f:ℂ)*(y.c:ℂ))*z+((x.d:ℂ)*(y.f:ℂ)+(x.e:ℂ)*(y.e:ℂ)+(x.f:ℂ)*(y.d:ℂ))*z^2+((x.e:ℂ)*(y.f:ℂ)+(x.f:ℂ)*(y.e:ℂ))*(z^3-1)+((x.f:ℂ)*(y.f:ℂ))*(z^4-z)) * relation hz

theorem conj_power {z : ℂ} (hz : IsPrimitiveRoot z 9) {j : ℕ} (hj : j≤9) :
    conj (z^j)=z^(9-j) := by
  have unit : ‖z^j‖=1 := by rw [norm_pow,hz.norm'_eq_one (by decide),one_pow]
  have nz : z^j≠0 := by intro eq;rw [eq,norm_zero] at unit;norm_num at unit
  rw [←Complex.inv_eq_conj unit]
  apply mul_left_cancel₀ nz
  rw [mul_inv_cancel₀ nz,←pow_add,show j+(9-j)=9 by omega,hz.pow_eq_one]

theorem conj_value {z : ℂ} (hz : IsPrimitiveRoot z 9) (x : Z9) :
    value z (conjugate x)=conj (value z x) := by
  have r6 : z^6=-z^3-1 := by linear_combination relation hz
  have r7 : z^7=-z^4-z := by linear_combination z*relation hz
  have r8 : z^8=-z^5-z^2 := by linear_combination z^2*relation hz
  have c1:=conj_power hz (j:=1) (by decide)
  have c2:=conj_power hz (j:=2) (by decide)
  have c3:=conj_power hz (j:=3) (by decide)
  have c4:=conj_power hz (j:=4) (by decide)
  have c5:=conj_power hz (j:=5) (by decide)
  change conj (z^1)=z^8 at c1
  change conj (z^2)=z^7 at c2
  change conj (z^3)=z^6 at c3
  change conj (z^4)=z^5 at c4
  change conj (z^5)=z^4 at c5
  simp only [value,conjugate,map_add,map_mul,map_intCast,c1,c2,c3,c4,c5,r6,r7,r8]
  push_cast
  ring

@[simp] theorem sq_value {z : ℂ} (hz : IsPrimitiveRoot z 9) (x y : Z9) :
    value z (sq x y)=(dist (value z x) (value z y):ℂ)^2 := by
  rw [sq,mul_value hz,conj_value hz,sub_value,Complex.dist_eq]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (value z x-value z y)

@[simp] theorem one_value (z : ℂ) : value z one=1 := by simp [value,one]
@[simp] theorem zero_value (z : ℂ) : value z zero=0 := by simp [value,zero]

theorem root_value {z : ℂ} (hz : IsPrimitiveRoot z 9) (i : Fin 9) :
    value z (root i)=z^i.val := by
  have r6 : z^6=-z^3-1 := by linear_combination relation hz
  have r7 : z^7=-z^4-z := by linear_combination z*relation hz
  have r8 : z^8=-z^5-z^2 := by linear_combination z^2*relation hz
  fin_cases i <;> norm_num [root,vertices,value,r6,r7,r8] <;> ring

end Erdos132.NonagonEvaluation
#print axioms Erdos132.NonagonEvaluation.injective
#print axioms Erdos132.NonagonEvaluation.mul_value
#print axioms Erdos132.NonagonEvaluation.conj_value
#print axioms Erdos132.NonagonEvaluation.sq_value
#print axioms Erdos132.NonagonEvaluation.root_value
