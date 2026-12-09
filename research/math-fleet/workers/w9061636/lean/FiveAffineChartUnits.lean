import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

open Polynomial
namespace BealCM.FiveFibre.FormalPicard

/-- For any odd quintic, the affine hyperelliptic ring has only constant
units. The norm polynomial of a unit has degree zero, while a nonzero
y coefficient would give a leading-term parity contradiction. -/
theorem hyperelliptic_unit_constant {k : Type*} [Field k] (P : k[X]) (hP : P.natDegree=5)
    (a : QuadraticAlgebra k[X] P 0) (hu : IsUnit a) :
    ∃e:k, e≠0 ∧ a=algebraMap k[X] _ (C e) := by
  obtain ⟨v,hv⟩ := hu
  have hn : IsUnit (QuadraticAlgebra.norm a) := (hv ▸ v.isUnit).map QuadraticAlgebra.norm
  obtain ⟨b,hb⟩ := hn
  let z := (↑(b⁻¹):k[X])
  have he : QuadraticAlgebra.norm a*z=1 := by rw [←hb]; simp [z]
  have hp : (QuadraticAlgebra.norm a).natDegree=0 := by
    have h := congrArg Polynomial.natDegree he
    have nonzero : QuadraticAlgebra.norm a≠0 := (hb ▸ b.isUnit).ne_zero
    have nz : z≠0 := (b⁻¹).ne_zero
    rw [natDegree_mul nonzero nz,natDegree_one] at h
    omega
  have norm : a.re^2=QuadraticAlgebra.norm a+P*a.im^2 := by
    rw [QuadraticAlgebra.norm_def]; ring
  have im : a.im=0 := by
    by_contra hi
    have np : P≠0 := by intro he; simp [he] at hP
    have hden : (P*a.im^2).natDegree=5+2*a.im.natDegree := by
      rw [natDegree_mul np (pow_ne_zero _ hi),hP,natDegree_pow]; omega
    have hlt : (QuadraticAlgebra.norm a).natDegree<(P*a.im^2).natDegree := by omega
    have eq := congrArg Polynomial.natDegree norm
    rw [natDegree_add_eq_right_of_natDegree_lt hlt,natDegree_pow,hden] at eq
    omega
  have re : a.re.natDegree=0 := by
    rw [im,zero_pow (by decide),mul_zero,add_zero] at norm
    have eq := congrArg Polynomial.natDegree norm
    rw [natDegree_pow,hp] at eq
    omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero re
  have ha : a=algebraMap k[X] _ (C (a.re.coeff 0)) := by
    exact QuadraticAlgebra.ext (by simpa using hC) (by simpa using im)
  refine ⟨a.re.coeff 0,?_,ha⟩
  intro e
  have az : a=0 := by rw [ha,e,C_0,map_zero]
  exact v.ne_zero (hv.trans az)

theorem two_chart_units_constant {k : Type*} [Field k]
    (P Q:k[X]) (hp:P.natDegree=5) (hq:Q.natDegree=5)
    (a:QuadraticAlgebra k[X] P 0) (b:QuadraticAlgebra k[X] Q 0)
    (ua:IsUnit a) (ub:IsUnit b) :
    (∃c:k,c≠0 ∧ a=algebraMap k[X] _ (C c)) ∧
    (∃d:k,d≠0 ∧ b=algebraMap k[X] _ (C d)) :=
  ⟨hyperelliptic_unit_constant P hp a ua,hyperelliptic_unit_constant Q hq b ub⟩

#print axioms hyperelliptic_unit_constant
end BealCM.FiveFibre.FormalPicard
