import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Erdos132.RotationFrequencies

open Polynomial
open scoped Classical ComplexConjugate

/-- Real part of a nonconstant rotating coefficient, together with a static
energy. A pair with angular speed difference k has this squared-length form. -/
noncomputable def lengthSquare (energy : ℝ) (c : ℂ) (k : ℕ) (u : ℂ) : ℝ :=
  energy-2*(u^k*c).re

private theorem cleared {u : ℂ} (unit : ‖u‖=1) (c : ℂ) {k M : ℕ} (le : k≤M) :
    (((2*(u^k*c).re : ℝ) : ℂ))*u^M=c*u^(M+k)+conj c*u^(M-k) := by
  have norm : conj u*u=1 := by rw [Complex.conj_mul',unit]; norm_num
  have split : u^M=u^(M-k)*u^k := by rw [← pow_add,Nat.sub_add_cancel le]
  have cancel : u^M*(conj u)^k=u^(M-k) := by
    calc
      _ = u^(M-k)*(u^k*(conj u)^k) := by rw [← mul_assoc,← split]
      _ = _ := by rw [← mul_pow,mul_comm u (conj u),norm,one_pow,mul_one]
  rw [← Complex.add_conj,map_mul,map_pow]
  calc
    _ = c*(u^M*u^k)+conj c*(u^M*(conj u)^k) := by ring
    _ = _ := by rw [← pow_add,cancel]

private noncomputable def relation (k l : ℕ) (c d : ℂ) (energy : ℝ) : ℂ[X] :=
  monomial (k+k) c + monomial (k-k) (conj c) -
    (monomial (k+l) d + monomial (k-l) (conj d)) - monomial k (energy:ℂ)

private theorem relation_ne {k l : ℕ} (higher : l<k) {c : ℂ} (nonzero : c≠0)
    (d : ℂ) (energy : ℝ) : relation k l c d energy≠0 := by
  intro vanish
  have eq := congrArg (fun q : ℂ[X] => q.coeff (k+k)) vanish
  have h1 : k-k≠k+k := by omega
  have h2 : k+l≠k+k := by omega
  have h3 : k-l≠k+k := by omega
  have h4 : k≠k+k := by omega
  apply nonzero
  simpa only [relation,coeff_sub,coeff_add,coeff_monomial,ite_self,if_pos rfl,
    if_neg h1,if_neg h2,if_neg h3,if_neg h4,add_zero,sub_zero,zero_add,coeff_zero] using eq

private theorem root_of_coincidence {u : ℂ} (unit : ‖u‖=1) {k l : ℕ} (low : l≤k)
    {c d : ℂ} {e f : ℝ} (same : lengthSquare e c k u=lengthSquare f d l u) :
    (relation k l c d (e-f)).IsRoot u := by
  have realEq : 2*(u^k*c).re-2*(u^l*d).re=e-f := by unfold lengthSquare at same; linarith
  have eq : (((2*(u^k*c).re:ℝ):ℂ)-((2*(u^l*d).re:ℝ):ℂ))*u^k=((e-f:ℝ):ℂ)*u^k := by
    exact congrArg (fun z : ℂ => z*u^k) (by exact_mod_cast realEq)
  rw [sub_mul,cleared unit c (le_refl k),cleared unit d low] at eq
  apply IsRoot.def.mpr
  simp only [relation,eval_sub,eval_add,eval_monomial]
  exact sub_eq_zero.mpr eq

/-- Harmonics of different rotation speeds can coincide only at finitely
many unit phases. The lower frequency can be zero and its coefficient can vanish. -/
theorem finite_coincidences {k l : ℕ} (higher : l<k) {c : ℂ} (nonzero : c≠0)
    (d : ℂ) (e f : ℝ) :
    {u : ℂ | ‖u‖=1 ∧ lengthSquare e c k u=lengthSquare f d l u}.Finite := by
  apply (Polynomial.finite_setOfPred_isRoot (relation_ne higher nonzero d (e-f))).subset
  intro u hu
  exact root_of_coincidence hu.1 higher.le hu.2

end Erdos132.RotationFrequencies

#print axioms Erdos132.RotationFrequencies.finite_coincidences
