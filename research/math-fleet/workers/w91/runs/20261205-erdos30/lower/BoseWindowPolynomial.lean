import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

namespace W91.BoseCriticalMoment

open Polynomial

noncomputable section

variable {E : Type*} [Field E]

/-- The product vanishes at a nonzero phase exactly when one of the
consecutive exponents has trace one. -/
def windowPoly (x y : E) (q L : ℕ) : Polynomial E :=
  ∏ i ∈ Finset.range L, (1-C (x^i)*X-C (y^i)*X^q)

theorem windowPoly_eval (x y z : E) (q L : ℕ) :
    (windowPoly x y q L).eval z =
    ∏ i ∈ Finset.range L, (1-x^i*z-y^i*z^q) := by
  simp [windowPoly,Polynomial.eval_prod]

theorem windowPoly_degree (x y : E) (q L : ℕ) (hq : 0 < q) :
    (windowPoly x y q L).natDegree≤L*q := by
  induction L with
  | zero => simp [windowPoly]
  | succ L ih =>
    have hfactor : (1-C (x^L)*X-C (y^L)*X^q).natDegree≤q := by
      compute_degree
      omega
    have he : windowPoly x y q (L+1) =
        windowPoly x y q L*(1-C (x^L)*X-C (y^L)*X^q) := by
      simp only [windowPoly,Finset.prod_range_succ]
    rw [he,Nat.succ_mul]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih hfactor)

private theorem two_multiples (M i : ℕ) (hM : 0 < M) (hi : i < 2*M) :
    M∣i ↔ i=0 ∨ i=M := by
  constructor
  · rintro ⟨k,rfl⟩
    by_cases hz : k=0
    · simp [hz]
    by_cases ho : k=1
    · simp [ho]
    have hk : 2≤k := by omega
    have hb := Nat.mul_le_mul_left M hk
    rw [Nat.mul_comm M 2] at hb
    omega
  · rintro (rfl | rfl) <;> simp

/-- Below twice the order of the unit group, the constant and middle
coefficient alone give the unit-group evaluation sum. -/
theorem unit_moment [Fintype E] [DecidableEq E] (P : Polynomial E) (M : ℕ) (hM : 0 < M)
    (hcard : Fintype.card E-1=M) (hdeg : P.natDegree < 2*M) :
    ∑ z : Eˣ, P.eval (z:E) = -P.coeff 0-P.coeff M := by
  classical
  have hcoeff (i : ℕ) (hi : i∈Finset.range (2*M)) :
      P.coeff i * (∑ z : Eˣ, (z:E)^i) =
      (if i=0 then -P.coeff 0 else 0) + (if i=M then -P.coeff M else 0) := by
    rw [FiniteField.sum_pow_units,hcard]
    simp only [two_multiples M i hM (Finset.mem_range.mp hi)]
    by_cases h0 : i=0
    · subst i
      simp [Nat.ne_of_gt hM,Ne.symm (Nat.ne_of_gt hM)]
    by_cases hm : i=M
    · subst i
      simp [h0]
    · simp [h0,hm]
  calc
    ∑ z : Eˣ, P.eval (z:E) =
      ∑ z : Eˣ, ∑ i ∈ Finset.range (2*M), P.coeff i*(z:E)^i := by
        apply Finset.sum_congr rfl
        intro z _
        exact Polynomial.eval_eq_sum_range' hdeg _
    _ = ∑ i ∈ Finset.range (2*M), P.coeff i*(∑ z : Eˣ, (z:E)^i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (2*M),
        ((if i=0 then -P.coeff 0 else 0)+(if i=M then -P.coeff M else 0)) :=
      Finset.sum_congr rfl hcoeff
    _ = -P.coeff 0-P.coeff M := by
      have ha : 0 < 2*M := by omega
      have hb : M < 2*M := by omega
      simp [Finset.sum_add_distrib,ha,hb,sub_eq_add_neg]

end

end W91.BoseCriticalMoment
