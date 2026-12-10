import HorizontalConflictRepair

/-! Finite signed-flow comparison for the nonneutral quotient debt bound.
The network existence and its application to the cube remain separate. -/

open Finset
open scoped BigOperators Classical

namespace MathFleet.W58.PricedFlowDebt

theorem midpoint_bounds {c d a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hca : a ≤ c + d) (hcb : b ≤ c - d) :
    |(a-b)/2| ≤ (a+b)/2 ∧ |d-(a-b)/2| ≤ c-(a+b)/2 := by
  constructor
  · apply abs_le.mpr
    constructor <;> linarith
  · apply abs_le.mpr
    constructor <;> linarith

private theorem abs_sum_bound {E : Type*} (s : Finset E) (w : E → ℝ) :
    |∑ e ∈ s, w e| ≤ ∑ e ∈ s, |w e| := by
  apply abs_le.mpr
  constructor
  · have hh : (∑ e ∈ s, -(w e)) ≤ ∑ e ∈ s, |w e| :=
      Finset.sum_le_sum (fun e _ => neg_le_abs (w e))
    rw [Finset.sum_neg_distrib] at hh
    linarith
  · exact Finset.sum_le_sum (fun e _ => le_abs_self (w e))

noncomputable def divergence {E Q : Type*} [Fintype E] [DecidableEq Q]
    (tail head : E → Q) (w : E → ℝ) (v : Q) : ℝ :=
  ∑ e, ((if tail e = v then w e else 0) - (if head e = v then w e else 0))

private theorem abs_incidence {Q : Type*} [DecidableEq Q]
    (a b v : Q) (w : ℝ) :
    |(if a = v then w else 0) - (if b = v then w else 0)| ≤
      (if a = v then |w| else 0) + (if b = v then |w| else 0) := by
  by_cases ha : a = v
  · by_cases hb : b = v
    · simp only [if_pos ha, if_pos hb, sub_self, abs_zero]
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    · simp [ha, hb]
  · by_cases hb : b = v
    · simp [ha, hb]
    · simp [ha, hb]

theorem divergence_l1 {E Q : Type*} [Fintype E] [Fintype Q] [DecidableEq Q]
    (tail head : E → Q) (w : E → ℝ) :
    (∑ v, |divergence tail head w v|) ≤ 2 * ∑ e, |w e| := by
  calc
    (∑ v, |divergence tail head w v|) ≤
        ∑ v, ∑ e, ((if tail e = v then |w e| else 0) +
          (if head e = v then |w e| else 0)) := by
      apply Finset.sum_le_sum
      intro v _
      unfold divergence
      exact (abs_sum_bound Finset.univ _).trans
        (Finset.sum_le_sum (fun e _ => abs_incidence (tail e) (head e) v (w e)))
    _ = ∑ e, ∑ v, ((if tail e = v then |w e| else 0) +
          (if head e = v then |w e| else 0)) := Finset.sum_comm
    _ = 2 * ∑ e, |w e| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_add_distrib]
      simp [eq_comm, two_mul]

theorem divergence_sub {E Q : Type*} [Fintype E] [DecidableEq Q]
    (tail head : E → Q) (w g : E → ℝ) (v : Q) :
    divergence tail head (fun e => w e - g e) v =
      divergence tail head w v - divergence tail head g v := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem divergence_approx {E Q : Type*} [Fintype E] [Fintype Q] [DecidableEq Q]
    (tail head : E → Q) (w g : E → ℝ) (M : ℝ)
    (hg : ∀ v, divergence tail head g v = 0)
    (hM : (∑ e, |w e - g e|) ≤ M) :
    (∑ v, |divergence tail head w v|) ≤ 2 * M := by
  have he : ∀ v, divergence tail head (fun e => w e - g e) v =
      divergence tail head w v := by
    intro v
    rw [divergence_sub, hg v, sub_zero]
  calc
    (∑ v, |divergence tail head w v|) =
        ∑ v, |divergence tail head (fun e => w e - g e) v| := by
      simp only [he]
    _ ≤ 2 * ∑ e, |w e - g e| := divergence_l1 tail head _
    _ ≤ 2 * M := by linarith

/-- The arc list consists of interclass arcs; each crosses a family cut
forwards or backwards. Perturbed capacities are supported on forward arcs. -/
theorem arc_debt {E : Type*} [Fintype E]
    (c f d g : E → ℝ) (F R : E → Prop) [DecidablePred F] [DecidablePred R]
    (hcover : ∀ e, F e ∨ R e) (hd : ∀ e, ¬ F e → d e = 0)
    (hf : ∀ e, |g e| ≤ f e) (hs : ∀ e, |d e - g e| ≤ c e - f e) :
    (∑ e, |d e - g e|) ≤
      ∑ e, ((if F e then c e - f e else 0) + (if R e then f e else 0)) := by
  apply Finset.sum_le_sum
  intro e _
  by_cases hF : F e
  · rw [if_pos hF]
    by_cases hR : R e
    · rw [if_pos hR]
      have hn := (abs_nonneg (g e)).trans (hf e)
      linarith [hs e]
    · simpa [hR] using hs e
  · have hR : R e := (hcover e).resolve_left hF
    rw [if_neg hF, if_pos hR, hd e hF, zero_sub, abs_neg, zero_add]
    exact hf e

theorem circulation_debt {E Q : Type*} [Fintype E] [Fintype Q] [DecidableEq Q]
    (tail head : E → Q) (c f d g : E → ℝ)
    (F R : E → Prop) [DecidablePred F] [DecidablePred R]
    (hcover : ∀ e, F e ∨ R e) (hd : ∀ e, ¬ F e → d e = 0)
    (hf : ∀ e, |g e| ≤ f e) (hs : ∀ e, |d e - g e| ≤ c e - f e)
    (hg : ∀ v, divergence tail head g v = 0) :
    (∑ v, |divergence tail head d v|) ≤
      2 * ∑ e, ((if F e then c e - f e else 0) + (if R e then f e else 0)) :=
  divergence_approx tail head d g _ hg (arc_debt c f d g F R hcover hd hf hs)

#print axioms midpoint_bounds
#print axioms divergence_l1
#print axioms divergence_sub
#print axioms divergence_approx
#print axioms arc_debt
#print axioms circulation_debt

end MathFleet.W58.PricedFlowDebt
