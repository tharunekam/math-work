import GhostDeletion
import ComplexGhostEdge

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostStatistic

open WastlundGhostDeletion

variable {R C : Type*} [Fintype R] [Fintype C]

abbrev Edge (R C : Type*) := Option R × C

def uniqueBest (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (s : Finset (Edge R C)) : Prop :=
  best F w x s ∧ ∀ t, best F w x t → t=s

theorem uniqueEq {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    {s t : Finset (Edge R C)} (hs : uniqueBest F w x s) (ht : uniqueBest F w x t) : s=t :=
  ht.2 s hs.1

def recorded (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) : ℂ := by
  classical
  exact ∑ s : Finset (Edge R C), if uniqueBest F w x s ∧ (ghostColumns s).card = d
    then Complex.exp (z*(amount w x s:ℂ)) else 0

theorem onWinner {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    (z : ℂ) {d : ℕ} {s : Finset (Edge R C)} (hs : uniqueBest F w x s)
    (hd : (ghostColumns s).card = d) : recorded F w x z d = Complex.exp (z*(amount w x s:ℂ)) := by
  classical
  unfold recorded
  rw [Finset.sum_eq_single s, if_pos ⟨hs,hd⟩]
  · intro t _ ht
    exact if_neg (fun h => ht (uniqueEq h.1 hs))
  · simp

theorem absent {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    (z : ℂ) (d : ℕ) (h : ¬ ∃ s, uniqueBest F w x s ∧ (ghostColumns s).card = d) :
    recorded F w x z d = 0 := by
  classical
  exact Finset.sum_eq_zero fun s _ => if_neg (fun hs => h ⟨s,hs⟩)

theorem measurableAmount (w : R → C → ℝ) (s : Finset (Edge R C)) :
    Measurable (fun x => amount w x s) := by
  classical
  apply Finset.measurable_sum
  rintro ⟨o,c⟩ _
  cases o with
  | none => exact measurable_pi_apply c
  | some r => exact measurable_const

theorem measurableBest (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (s : Finset (Edge R C)) :
    MeasurableSet {x | best F w x s} := by
  classical
  unfold best
  by_cases hs : s ∈ F
  · simp only [hs,true_and, Set.setOf_forall]
    exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurableAmount w s) (measurableAmount w t)
  · simp [hs]

theorem measurableUnique (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (s : Finset (Edge R C)) :
    MeasurableSet {x | uniqueBest F w x s} := by
  classical
  have h (t : Finset (Edge R C)) : MeasurableSet {x | best F w x t → t=s} := by
    by_cases e : t=s
    · simp [e]
    · have he : {x | best F w x t → t=s} = {x | best F w x t}ᶜ := by
        ext x
        simp [e]
      rw [he]
      exact (measurableBest F w t).compl
  change MeasurableSet ({x | best F w x s} ∩ {x | ∀ t, best F w x t → t=s})
  exact (measurableBest F w s).inter (by simp_rw [Set.setOf_forall]; exact MeasurableSet.iInter h)

theorem measurableRecorded (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (z : ℂ) (d : ℕ) :
    Measurable (fun x => recorded F w x z d) := by
  classical
  unfold recorded
  apply Finset.measurable_sum
  intro s _
  by_cases hd : (ghostColumns s).card=d
  · simp only [hd,and_true]
    apply Measurable.ite (measurableUnique F w s) _ measurable_const
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurableAmount w s)))
  · simp [hd,measurable_const]

theorem noCheap {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (B : ℝ)
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) (z : ℂ) (d : ℕ)
    (hs : (Finset.univ.filter (fun c => x c ≤ B)).card < d) : recorded F w x z d = 0 := by
  apply absent
  rintro ⟨s,hu,hd⟩
  have h := ghostCountCutoff F w x hw hx B hfeas s hu.1
  omega

theorem readOnCheap (F : Set (Finset (Edge R C))) (S : Set C)
    (w : R → C → ℝ) (x y : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c)
    (B : ℝ) (hS : {c | x c ≤ B} = S) (hxy : ∀ c ∈ S, x c=y c)
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) (z : ℂ) (d : ℕ) :
    recorded F w x z d = recorded (F ∩ {t | enabled S t}) w y z d := by
  classical
  have hb := readStratum F S w x y hw hx B hS hxy hfeas
  have hu (s : Finset (Edge R C)) :
      uniqueBest F w x s ↔ uniqueBest (F ∩ {t | enabled S t}) w y s := by
    constructor
    · rintro ⟨hs,hu⟩
      exact ⟨(hb s).mp hs,fun t ht => hu t ((hb t).mpr ht)⟩
    · rintro ⟨hs,hu⟩
      exact ⟨(hb s).mpr hs,fun t ht => hu t ((hb t).mp ht)⟩
  unfold recorded
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : uniqueBest F w x s ∧ (ghostColumns s).card=d
  · have h' := (hu s).mp h.1
    rw [if_pos h,if_pos ⟨h',h.2⟩,samePrice S w x y hxy s h'.1.1.2]
  · rw [if_neg h, if_neg (fun h' => h ⟨(hu s).mpr h'.1,h'.2⟩)]

theorem dominated (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hfeas : ∃ t ∈ F, amount w x t ≤ q*B) (z : ℂ) (d : ℕ) :
    ‖recorded F w x z d‖ ≤ Real.exp ((max z.re 0 * q)*B) := by
  classical
  by_cases h : ∃ s, uniqueBest F w x s ∧ (ghostColumns s).card=d
  · obtain ⟨s,hs,hd⟩ := h
    obtain ⟨t,ht,hbound⟩ := hfeas
    rw [onWinner z hs hd]
    apply WastlundComplexGhostEdge.costDomination z _ q B _ hB hq ((hs.1.2 t ht).trans hbound)
    apply Finset.sum_nonneg
    rintro ⟨o,c⟩ _
    cases o with
    | none => exact hx c
    | some r => exact hw r c
  · rw [absent z d h,norm_zero]
    exact Real.exp_nonneg _

end WastlundGhostStatistic
