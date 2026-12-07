import CyclotomicSplitModel
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace Erdos132.CyclotomicPolynomialSieve
open Polynomial
open scoped BigOperators Matrix

/-- A nonzero finite reduction of one resultant rules out any simultaneous
root of the characteristic-zero equations, even when the second degree drops. -/
theorem no_common_root {R K L : Type*} [CommRing R] [Field K] [Field L]
    (actual : R→+*K) (faithfulMap : Function.Injective actual) (finite : R→+*L)
    (f g : R[X]) {m n : ℕ} (hf : f.natDegree≤m) (hg : g.natDegree≤n)
    (nontrivial : m≠0 ∨ n≠0) (passed : (f.map finite).resultant (g.map finite) m n≠0)
    (w : K) (first : f.eval₂ actual w=0) (second : g.eval₂ actual w=0) : False := by
  obtain ⟨a,b,_ha,_hb,eq⟩:=exists_mul_add_mul_eq_C_resultant f g hf hg nontrivial
  have atW:=congrArg (fun p : R[X]=>p.eval₂ actual w) eq
  simp only [eval₂_add,eval₂_mul,eval₂_C,first,second,zero_mul,add_zero] at atW
  have vanishes : f.resultant g m n=0 := faithfulMap (atW.symm.trans (map_zero actual).symm)
  apply passed
  rw [resultant_map_map,vanishes,map_zero]

/-- A saturated polynomial still vanishes at every admissible original root.
The two signed polynomial identities can be checked independently in the
integral cyclotomic ring, with any ordinary scaling factors. -/
theorem saturated_root {K : Type*} [Field K] {f h g b q : K[X]}
    (c d : K) (dc : d≠0) (n : ℕ) (split : C c*f=h*g) (support : C d*b^n=h*q)
    {w : K} (eq : f.eval w=0) (allowed : b.eval w≠0) : g.eval w=0 := by
  have no : h.eval w≠0 := by
    intro zero
    have H:=congrArg (fun p : K[X]=>p.eval w) support
    simp only [eval_mul,eval_C,eval_pow,zero,zero_mul] at H
    exact (mul_ne_zero dc (pow_ne_zero _ allowed)) H
  have G:=congrArg (fun p : K[X]=>p.eval w) split
  simp only [eval_mul,eval_C,eq,mul_zero] at G
  exact (mul_eq_zero.mp G.symm).resolve_left no

/-- A degree-bounded block of simultaneous old-label products can be
discharged by a single determinant of their reduced coefficient rows. -/
theorem matrix_obstruction {R K L : Type*} [CommRing R] [Field K] [Field L]
    (actual : R→+*K) (faithfulMap : Function.Injective actual) (finite : R→+*L)
    {n : ℕ} (hn : 0<n) (f : R[X]) (polys : Fin n→R[X]) (w : K)
    (first : f.eval₂ actual w=0) (equations : ∀i,(polys i).eval₂ actual w=0)
    (degrees : ∀i,((polys i)%ₘf).natDegree<n)
    (passed : (finite.mapMatrix (fun i (j : Fin n)=>((polys i)%ₘf).coeff j.val)).det≠0) : False := by
  let M : Matrix (Fin n) (Fin n) R:=fun i j=>((polys i)%ₘf).coeff j.val
  let v : Fin n→K:=fun j=>w^j.val
  have killed : (actual.mapMatrix M).mulVec v=0 := by
    funext i
    change (∑j : Fin n,actual (((polys i)%ₘf).coeff j.val)*w^j.val)=0
    rw [Fin.sum_univ_eq_sum_range,←eval₂_eq_sum_range' actual (degrees i) w,
      eval₂_modByMonic_eq_self_of_root first,equations]
  let i : Fin n:=⟨0,hn⟩
  have nz : v i∈nonZeroDivisors K := by simp [v,i]
  have detZero:=Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors killed nz
  have integral : M.det=0 := faithfulMap (by rw [actual.map_det,map_zero];exact detZero)
  apply passed
  change (finite.mapMatrix M).det=0
  rw [←finite.map_det,integral,map_zero]

end Erdos132.CyclotomicPolynomialSieve
#print axioms Erdos132.CyclotomicPolynomialSieve.no_common_root
#print axioms Erdos132.CyclotomicPolynomialSieve.saturated_root
#print axioms Erdos132.CyclotomicPolynomialSieve.matrix_obstruction
