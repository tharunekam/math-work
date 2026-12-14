import Mathlib

open scoped BigOperators
open Module Cardinal Set Submodule

namespace Erdos552

theorem degree_commutator_rank_add {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) : (A+B).rank ≤ A.rank+B.rank := by
  change Cardinal.toNat (LinearMap.rank (A+B).mulVecLin) ≤
    Cardinal.toNat (LinearMap.rank A.mulVecLin) +
      Cardinal.toNat (LinearMap.rank B.mulVecLin)
  rw [Matrix.mulVecLin_add]
  have ha := rank_lt_aleph0 ℝ (LinearMap.range A.mulVecLin)
  have hb := rank_lt_aleph0 ℝ (LinearMap.range B.mulVecLin)
  rw [← Cardinal.toNat_add ha hb]
  exact Cardinal.toNat_le_toNat (LinearMap.rank_add_le _ _) (by
    exact Cardinal.add_lt_aleph0 ha hb)

theorem degree_commutator_rank_bound {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) : (A*B-B*A).rank ≤ 2*B.rank := by
  rw [show A*B-B*A = A*B+B*(-A) by simp [sub_eq_add_neg]]
  have h := degree_commutator_rank_add (A*B) (B*(-A))
  have h1 := Matrix.rank_mul_le_right A B
  have h2 := Matrix.rank_mul_le_left B (-A)
  omega

theorem degree_commutator_perturbation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A D B C : Matrix ι ι ℝ) (h : D=A*A+B+C) (hc : C.rank ≤ 1) :
    (A*D-D*A).rank ≤ 2*(B.rank+1) := by
  have he : A*D-D*A = A*(B+C)-(B+C)*A := by
    rw [h]
    noncomm_ring
  rw [he]
  have h1 := degree_commutator_rank_bound A (B+C)
  have h2 := degree_commutator_rank_add B C
  omega

theorem degree_commutator_bernoulli_moment (p : ℝ) :
    p*(1-p)^4+(1-p)*p^4+3*(p*(1-p))^2=p*(1-p) := by
  ring

theorem degree_commutator_impure_row (s l : ℝ) (hs : 2 ≤ s)
    (hl : 1 ≤ l) (hu : l ≤ s-1) :
    1/2 ≤ l*(1-l/s) := by
  have hs0 : 0 < s := by linarith
  have h : s/2 ≤ l*(s-l) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ s-l-1 by linarith)]
  have he : l*(1-l/s)=l*(s-l)/s := by
    field_simp <;> ring
  rw [he, le_div_iff₀ hs0]
  linarith

end Erdos552

#print axioms Erdos552.degree_commutator_rank_add
#print axioms Erdos552.degree_commutator_rank_bound
#print axioms Erdos552.degree_commutator_perturbation
#print axioms Erdos552.degree_commutator_bernoulli_moment
#print axioms Erdos552.degree_commutator_impure_row
