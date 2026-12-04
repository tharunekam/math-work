import GhostBoardSections
import GhostMixed
import GhostStatisticLimit

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostBoardObservable

open WastlundGhostDeletion WastlundGhostStatistic WastlundGhostMixed WastlundGhostStatisticLimit
open WastlundGhostBoardSections WastlundGhostBoardMoments WastlundGhostVolume

variable {Ω R C : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype C]
  {w : Ω → R → C → ℝ} {x : Ω → C → ℝ}

theorem jointAmount (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (s : Finset (Edge R C)) :
    Measurable (fun p => amount (w p) (x p) s) := by
  classical
  apply Finset.measurable_sum
  rintro ⟨o,c⟩ _
  cases o with
  | none => exact hx c
  | some r => exact hw r c

theorem jointBest (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (F : Set (Finset (Edge R C))) (s : Finset (Edge R C)) :
    MeasurableSet {p | best F (w p) (x p) s} := by
  classical
  unfold best
  by_cases hs : s ∈ F
  · simp only [hs, true_and, Set.setOf_forall]
    exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      measurableSet_le (jointAmount hw hx s) (jointAmount hw hx t)
  · simp [hs]

theorem jointUnique (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (F : Set (Finset (Edge R C))) (s : Finset (Edge R C)) :
    MeasurableSet {p | uniqueBest F (w p) (x p) s} := by
  classical
  have h (t : Finset (Edge R C)) : MeasurableSet {p | best F (w p) (x p) t → t=s} := by
    by_cases e : t=s
    · simp [e]
    · have he : {p | best F (w p) (x p) t → t=s} = {p | best F (w p) (x p) t}ᶜ := by
        ext p
        simp [e]
      rw [he]
      exact (jointBest hw hx F t).compl
  change MeasurableSet ({p | best F (w p) (x p) s} ∩ {p | ∀ t, best F (w p) (x p) t → t=s})
  exact (jointBest hw hx F s).inter (by simp_rw [Set.setOf_forall]; exact MeasurableSet.iInter h)

theorem jointRecorded (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (F : Set (Finset (Edge R C))) (z : ℂ) (d : ℕ) :
    Measurable (fun p => recorded F (w p) (x p) z d) := by
  classical
  unfold recorded
  apply Finset.measurable_sum
  intro s _
  by_cases hd : (ghostColumns s).card=d
  · simp only [hd,and_true]
    apply Measurable.ite (jointUnique hw hx F s) _ measurable_const
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (jointAmount hw hx s)))
  · simp [hd,measurable_const]

theorem jointMixed (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (small large : Set (Finset (Edge R C)))
    (z : ℂ) (d : ℕ) : Measurable (fun p => mixed small large (w p) (x p) z d) := by
  classical
  apply (jointRecorded hw hx small 0 d).mul
  exact Finset.measurable_sum _ fun j _ => jointRecorded hw hx large z j

theorem measurableBoardEntry {m n : ℕ} {T : Type*} [MeasurableSpace T]
    (r : Fin m) (c : Fin n) : Measurable (fun p : Board m n × T => p.1 r c) :=
  (measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_fst)

theorem jointFill [DecidableEq C] {B : Ω → ℝ} (hB : Measurable B) (S : Finset C) (c : C) :
    Measurable (fun p : Ω × (S → ℝ) => fill S (B p.1) p.2 c) := by
  classical
  by_cases hc : c ∈ S
  · simpa only [fill, dif_pos hc] using
      ((measurable_pi_apply (⟨c,hc⟩ : S)).comp (measurable_snd : Measurable (Prod.snd : Ω × (S → ℝ) → S → ℝ)))
  · simpa only [fill, dif_neg hc] using
      ((hB.comp (measurable_fst : Measurable (Prod.fst : Ω × (S → ℝ) → Ω))).add measurable_const :
        Measurable (fun p : Ω × (S → ℝ) => B p.1 + 1))

theorem fill_nonnegative [DecidableEq C] {B : ℝ} (hB : 0 ≤ B) (S : Finset C)
    {v : S → ℝ} (hv : v ∈ cube (↥S) B) (c : C) : 0 ≤ fill S B v c := by
  classical
  by_cases hc : c ∈ S
  · simpa only [fill, dif_pos hc] using hv.1 (⟨c,hc⟩ : S)
  · simp only [fill, dif_neg hc]
    linarith

end WastlundGhostBoardObservable
