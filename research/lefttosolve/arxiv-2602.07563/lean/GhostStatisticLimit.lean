import GhostStatistic
import GhostLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostStatisticLimit

open WastlundGhostStatistic WastlundGhostDeletion WastlundGhostVolume
open WastlundGhostClassifier WastlundGhostDisintegration

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]

def fill (S : Finset C) (B : ℝ) (v : S → ℝ) (c : C) : ℝ :=
  if h : c ∈ S then v ⟨c,h⟩ else B+1

def readValue (F : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (z : ℂ) (d : ℕ) (D : ℝ) (x : C → ℝ) : ℂ := by
  classical
  exact if ∀ c, 0 ≤ x c then D⁻¹ • recorded F w x z d else 0

theorem measurableRead (F : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (z : ℂ) (d : ℕ) (D : ℝ) : Measurable (readValue F w z d D) := by
  classical
  have hn : MeasurableSet {x : C → ℝ | ∀ c, 0 ≤ x c} := by
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun c => measurableSet_le measurable_const (measurable_pi_apply c)
  exact Measurable.ite hn (measurable_const.smul (measurableRecorded F w z d)) measurable_const

theorem measurableFill (S : Finset C) (B : ℝ) : Measurable (fill S B) := by
  classical
  apply measurable_pi_iff.mpr
  intro c
  by_cases h : c ∈ S
  · simpa [fill,h] using (measurable_pi_apply (⟨c,h⟩ : S))
  · simp [fill,h,measurable_const]

/-- A fixed all-ordinary competitor remains allowed at every stratum and
has unchanged cost for every choice of ghost costs. -/
theorem feasibleEvery (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (base : Finset (Edge R C))
    (hb : base ∈ F) (hn : enabled (∅ : Set C) base) (B : ℝ)
    (hp : amount w (fun _ => 0) base ≤ B) (S : Set C) (x : C → ℝ) :
    ∃ t ∈ F ∩ {t | enabled S t}, amount w x t ≤ B := by
  have he : enabled S base := fun c hc => False.elim (hn c hc)
  refine ⟨base,⟨hb,he⟩,?_⟩
  rw [samePrice (∅ : Set C) w x (fun _ => 0) (fun _ h => h.elim) base hn]
  exact hp

theorem readBound (F : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hfeas : ∀ x : C → ℝ, ∃ t ∈ F, amount w x t ≤ q*B) (z : ℂ) (d : ℕ) (x : C → ℝ) :
    ‖readValue F w z d (Real.exp ((max z.re 0*q)*B)) x‖ ≤ 1 := by
  classical
  by_cases hx : ∀ c, 0 ≤ x c
  · simp only [readValue,if_pos hx,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.exp_nonneg _))]
    rw [← div_eq_inv_mul]
    exact (div_le_one (Real.exp_pos _)).mpr (dominated F w x hw hx q B hq hB (hfeas x) z d)
  · simp [readValue,hx]

theorem exactRead (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (hw : ∀ r c, 0 ≤ w r c)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∀ x : C → ℝ, ∃ t ∈ F, amount w x t ≤ B)
    (z : ℂ) (d : ℕ) (D : ℝ) (S : Finset C) (x : C → ℝ) (hS : cheap B x = S) :
    readValue F w z d D x = readValue (F ∩ {t | enabled (S : Set C) t}) w z d D
      (fill S B (fun i => x i)) := by
  classical
  let y := fill S B (fun i => x i)
  have hy (c : C) (hc : c ∈ S) : x c = y c := by simp [y,fill,hc]
  have eqS : {c | x c ≤ B} = (S : Set C) := by
    ext c
    rw [← hS]
    exact (mem_cheap B x c).symm
  by_cases hx : ∀ c, 0 ≤ x c
  · have hy₀ : ∀ c, 0 ≤ y c := by
      intro c
      by_cases hc : c ∈ S
      · rw [← hy c hc]
        exact hx c
      · simp [y,fill,hc]; linarith
    change readValue F w z d D x = readValue _ w z d D y
    simp only [readValue,if_pos hx,if_pos hy₀]
    rw [readOnCheap F S w x y hw hx B eqS hy (hfeas x) z d]
  · have hy₀ : ¬∀ c, 0 ≤ y c := by
      push_neg at hx
      obtain ⟨c,hc⟩ := hx
      have hmem : c ∈ (S : Set C) := eqS ▸ (show c ∈ {j | x j ≤ B} from hc.le.trans hB)
      intro hy'
      exact (not_le_of_gt hc) ((hy c hmem).symm ▸ hy' c)
    change readValue F w z d D x = readValue _ w z d D y
    simp [readValue,hx,hy₀]

end WastlundGhostStatisticLimit
