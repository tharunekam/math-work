import WilsonHolonomy
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

namespace W9061591.WilsonLie
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped Matrix.Norms.Frobenius ComplexConjugate BigOperators

theorem skew_of_mem {g : GaugeGroup} {X : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ}
    (hx : X ∈ g.lieAlgebra) : star X = -X := by
  let M := Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ
  have path : (fun t : ℝ => NormedSpace.exp (t • star X) * NormedSpace.exp (t • X)) =
      fun _ => (1 : M) := by
    funext t
    have hs : star (NormedSpace.exp (t • X)) = NormedSpace.exp (t • star X) := by
      rw [NormedSpace.star_exp,star_smul,star_trivial]
    obtain ⟨u,hu⟩ := (g.generates X).mp hx t
    rw [← hs,← hu]
    exact Matrix.mem_unitaryGroup_iff'.mp u.val.property
  have left := hasDerivAt_exp_smul_const (star X) (0 : ℝ)
  have right := hasDerivAt_exp_smul_const X (0 : ℝ)
  have both := left.mul right
  simp only [zero_smul,NormedSpace.exp_zero,one_mul,mul_one] at both
  change HasDerivAt (fun t : ℝ => NormedSpace.exp (t • star X) * NormedSpace.exp (t • X)) (star X + X) 0 at both
  rw [path] at both
  have total : star X + X = 0 := by simpa only [add_comm] using both.unique (hasDerivAt_const 0 (1 : M))
  exact eq_neg_of_add_eq_zero_left total

theorem trace_square {g : GaugeGroup} {X : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ}
    (hx : X ∈ g.lieAlgebra) :
    -(X*X).trace.re = ∑ i, ∑ j, Complex.normSq (X j i) := by
  calc
    _ = (star X*X).trace.re := by rw [skew_of_mem hx,neg_mul,Matrix.trace_neg,Complex.neg_re]
    _ = _ := by
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (conj (X j i)*X j i).re = _
      rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

theorem trace_square_positive {g : GaugeGroup} {X : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ}
    (hx : X ∈ g.lieAlgebra) (hzero : X ≠ 0) : 0 < -(X*X).trace.re := by
  rw [trace_square hx]
  obtain ⟨i,j,hij⟩ : ∃ i j, X j i ≠ 0 := by
    by_contra! h
    exact hzero (Matrix.ext fun i j => h j i)
  apply Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)
  refine ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _) ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hij⟩
end W9061591.WilsonLie
