import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of scale in a fixed rational direction

The search for an interval-LCM collision pairs the positive and negative roots
of the centered consecutive-product polynomial. This file verifies strict
decrease of the resulting positive ratio in the squared scale.
It proves a search lemma, not the original Erdős conjecture.
-/

namespace JSP550Search

noncomputable section

def pairRatio (p q t c : ℝ) : ℝ := (t * p ^ 2 - c) / (t * q ^ 2 - c)

theorem pairRatio_pos {p q t c : ℝ}
    (hq : 0 < q) (hpq : q < p) (ht : 0 < t) (hc : c < t * q ^ 2) :
    0 < pairRatio p q t c := by
  have hp2 : q ^ 2 < p ^ 2 := by nlinarith
  have hh : t * q ^ 2 < t * p ^ 2 := mul_lt_mul_of_pos_left hp2 ht
  exact div_pos (by linarith) (by linarith)

theorem pairRatio_lt_of_scale_lt {p q u v c : ℝ}
    (hq : 0 < q) (hpq : q < p) (hc : 0 < c)
    (huv : u < v) (hcu : c < u * q ^ 2) :
    pairRatio p q v c < pairRatio p q u c := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
  have hp2 : 0 < p ^ 2 - q ^ 2 := by nlinarith
  have hdenu : 0 < u * q ^ 2 - c := by linarith
  have hdenv : 0 < v * q ^ 2 - c := by
    have hh := mul_lt_mul_of_pos_right huv hq2
    linarith
  unfold pairRatio
  apply (div_lt_div_iff₀ hdenv hdenu).mpr
  have hprod : 0 < c * (v - u) * (p ^ 2 - q ^ 2) :=
    mul_pos (mul_pos hc (sub_pos.mpr huv)) hp2
  nlinarith [hprod]

def pairedProduct (s : Finset ℝ) (p q t : ℝ) : ℝ :=
  ∏ c ∈ s, pairRatio p q t c

/-- For any finite nonempty family of positive paired-root squares, the
positive product ratio strictly decreases on its valid scale domain. -/
theorem pairedProduct_lt_of_scale_lt (s : Finset ℝ) (hs : s.Nonempty)
    {p q u v : ℝ} (hq : 0 < q) (hpq : q < p) (hu : 0 < u)
    (huv : u < v) (hc : ∀ c ∈ s, 0 < c ∧ c < u * q ^ 2) :
    pairedProduct s p q v < pairedProduct s p q u := by
  unfold pairedProduct
  apply Finset.prod_lt_prod_of_nonempty
  · intro c hcs
    apply pairRatio_pos hq hpq (hu.trans huv)
    have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
    exact (hc c hcs).2.trans (mul_lt_mul_of_pos_right huv hq2)
  · intro c hcs
    exact pairRatio_lt_of_scale_lt hq hpq (hc c hcs).1 huv (hc c hcs).2
  · exact hs

/-- In a fixed rational direction, the paired equation has at most one
positive squared scale beyond every paired root. -/
theorem pairedProduct_scale_unique (s : Finset ℝ) (hs : s.Nonempty)
    {p q u v : ℝ} (hq : 0 < q) (hpq : q < p)
    (hu : 0 < u) (hv : 0 < v)
    (hcu : ∀ c ∈ s, 0 < c ∧ c < u * q ^ 2)
    (hcv : ∀ c ∈ s, 0 < c ∧ c < v * q ^ 2)
    (heq : pairedProduct s p q u = pairedProduct s p q v) : u = v := by
  rcases lt_trichotomy u v with huv | huv | huv
  · exact False.elim ((ne_of_lt (pairedProduct_lt_of_scale_lt s hs hq hpq hu huv hcu)) heq.symm)
  · exact huv
  · exact False.elim ((ne_of_lt (pairedProduct_lt_of_scale_lt s hs hq hpq hv huv hcv)) heq)

#print axioms pairRatio_lt_of_scale_lt
#print axioms pairedProduct_scale_unique

end
end JSP550Search
