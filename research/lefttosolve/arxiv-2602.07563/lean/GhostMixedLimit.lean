import GhostMixed
import GhostStatisticLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostMixedLimit

open WastlundGhostStatistic WastlundGhostDeletion WastlundGhostMixed WastlundGhostStatisticLimit
open WastlundGhostClassifier WastlundGhostVolume WastlundGhostDisintegration

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]

theorem mixedBound (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hs : ∃ t ∈ small, amount w x t ≤ q*B) (hl : ∃ t ∈ large, amount w x t ≤ q*B) (z : ℂ) (d : ℕ) :
    ‖mixed small large w x z d‖ ≤ Real.exp ((max z.re 0*q)*B) := by
  classical
  have hmark : ‖recorded small w x 0 d‖ ≤ 1 := by
    simpa using (dominated small w x hw hx q B hq hB hs 0 d)
  have hfull : ‖fullValue large w x z‖ ≤ Real.exp ((max z.re 0*q)*B) := by
    by_cases hh : ∃ s, uniqueBest large w x s
    · obtain ⟨s,hs'⟩ := hh
      rw [fullWinner large w x z s hs',← onWinner z hs' (d := (ghostColumns s).card) rfl]
      exact dominated large w x hw hx q B hq hB hl z _
    · rw [noFullWinner large w x z hh,norm_zero]
      exact Real.exp_nonneg _
  unfold mixed
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hmark (norm_nonneg _)).trans (by simpa using hfull)

def readMixed (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (z : ℂ)
    (d : ℕ) (D : ℝ) (x : C → ℝ) : ℂ := by
  classical
  exact if ∀ c, 0 ≤ x c then D⁻¹ • mixed small large w x z d else 0

theorem measurableMixedRead (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (z : ℂ)
    (d : ℕ) (D : ℝ) : Measurable (readMixed small large w z d D) := by
  classical
  have hn : MeasurableSet {x : C → ℝ | ∀ c, 0 ≤ x c} := by
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun c => measurableSet_le measurable_const (measurable_pi_apply c)
  have hr : Measurable (fun x => D⁻¹ • mixed small large w x z d) :=
    (continuous_const_smul D⁻¹).measurable.comp (measurableMixed small large w z d)
  exact Measurable.ite hn hr measurable_const

theorem boundRead (small large : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hs : ∀ x : C → ℝ, ∃ t ∈ small, amount w x t ≤ q*B)
    (hl : ∀ x : C → ℝ, ∃ t ∈ large, amount w x t ≤ q*B) (z : ℂ) (d : ℕ) (x : C → ℝ) :
    ‖readMixed small large w z d (Real.exp ((max z.re 0*q)*B)) x‖ ≤ 1 := by
  classical
  by_cases hx : ∀ c, 0 ≤ x c
  · simp only [readMixed,if_pos hx,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.exp_nonneg _))]
    rw [← div_eq_inv_mul]
    exact (div_le_one (Real.exp_pos _)).mpr (mixedBound small large w x hw hx q B hq hB (hs x) (hl x) z d)
  · simp [readMixed,hx]

theorem exactMixed (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (hw : ∀ r c, 0 ≤ w r c)
    (B : ℝ) (hB : 0 ≤ B) (hs : ∀ x : C → ℝ, ∃ t ∈ small, amount w x t ≤ B)
    (hl : ∀ x : C → ℝ, ∃ t ∈ large, amount w x t ≤ B)
    (z : ℂ) (d : ℕ) (D : ℝ) (S : Finset C) (x : C → ℝ) (hS : cheap B x=S) :
    readMixed small large w z d D x =
      readMixed (small ∩ {t | enabled (S:Set C) t}) (large ∩ {t | enabled (S:Set C) t})
        w z d D (fill S B (fun i => x i)) := by
  classical
  let y := fill S B (fun i => x i)
  have hy (c : C) (hc : c ∈ S) : x c = y c := by simp [y,fill,hc]
  have eqS : {c | x c ≤ B} = (S : Set C) := by
    ext c
    rw [← hS]
    exact (mem_cheap B x c).symm
  have hypos : (∀ c, 0 ≤ y c) ↔ (∀ c, 0 ≤ x c) := by
    constructor
    · intro h c
      by_cases hc : c ∈ S
      · rw [hy c hc]; exact h c
      · have hlarge : B < x c := by
          apply lt_of_not_ge
          intro h
          apply hc
          rw [← hS]
          exact (mem_cheap B x c).mpr h
        exact hB.trans hlarge.le
    · intro h c
      by_cases hc : c ∈ S
      · rw [← hy c hc]; exact h c
      · simp [y,fill,hc]; linarith
  change readMixed small large w z d D x = readMixed _ _ w z d D y
  by_cases hx : ∀ c, 0 ≤ x c
  · simp only [readMixed,if_pos hx,if_pos (hypos.mpr hx)]
    rw [mixedRead small large S w x y hw hx B eqS hy (hs x) (hl x) z d]
  · have hyneg : ¬∀ c, 0 ≤ y c := fun h => hx (hypos.mp h)
    simp only [readMixed,if_neg hx,if_neg hyneg]

/-- The coefficient expansion for the full price marked by the smaller
optimum's ghost count, under the actual iid ghost-column law. -/
theorem mixedExpansion (small large : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (s t : Finset (Edge R C)) (hs : s∈small) (ht : t∈large)
    (hns : enabled (∅ : Set C) s) (hnt : enabled (∅ : Set C) t)
    (q B : ℝ) (hq : 0≤q) (hq₁ : q≤1) (hB : 0≤B)
    (hps : amount w (fun _ => 0) s ≤ q*B) (hpt : amount w (fun _ => 0) t ≤ q*B)
    (h : ℝ) (hh : 0<h) (z : ℂ) (d : ℕ) :
    let D := Real.exp ((max z.re 0*q)*B)
    let Y := readMixed small large w z d D
    let V := fun (S : Finset C) (v : S → ℝ) =>
      readMixed (small ∩ {a | enabled (S:Set C) a}) (large ∩ {a | enabled (S:Set C) a})
        w z d D (fill S B v)
    ‖(h^d)⁻¹ • (∫ x, Y x ∂law C h) -
       ∑ S ∈ (Finset.univ : Finset C).powersetCard d, ∫ v in cube (↥S) B, V S v‖ ≤
       h*B^(d+1)*((Fintype.card C:ℝ)*((Fintype.card C).choose d:ℝ)+((Fintype.card C).choose (d+1):ℝ)) := by
  classical
  let D := Real.exp ((max z.re 0*q)*B)
  have fs (S : Set C) (x : C → ℝ) := feasibleEvery small w s hs hns (q*B) hps S x
  have fl (S : Set C) (x : C → ℝ) := feasibleEvery large w t ht hnt (q*B) hpt S x
  have smallFit (x : C → ℝ) : ∃ a∈small, amount w x a ≤ q*B := by
    obtain ⟨a,ha,he⟩ := fs univ x
    exact ⟨a,ha.1,he⟩
  have largeFit (x : C → ℝ) : ∃ a∈large, amount w x a ≤ q*B := by
    obtain ⟨a,ha,he⟩ := fl univ x
    exact ⟨a,ha.1,he⟩
  have sub : q*B ≤ B := by nlinarith
  have sb (x : C → ℝ) : ∃ a∈small, amount w x a ≤ B := by
    obtain ⟨a,ha,he⟩ := smallFit x
    exact ⟨a,ha,he.trans sub⟩
  have lb (x : C → ℝ) : ∃ a∈large, amount w x a ≤ B := by
    obtain ⟨a,ha,he⟩ := largeFit x
    exact ⟨a,ha,he.trans sub⟩
  apply WastlundGhostLimit.expansion hh hB d (readMixed small large w z d D)
      (measurableMixedRead small large w z d D) (boundRead small large w hw q B hq hB smallFit largeFit z d)
  · intro S
    exact (measurableMixedRead _ _ w z d D).comp (measurableFill S B)
  · intro S v _
    exact boundRead _ _ w hw q B hq hB (fs (S:Set C)) (fl (S:Set C)) z d _
  · intro x hc
    by_cases hx : ∀ c, 0 ≤ x c
    · simp only [readMixed,if_pos hx]
      rw [mixedNoCheap small large w x hw hx B (sb x) z d hc,smul_zero]
    · simp [readMixed,hx]
  · intro S _ x he
    exact exactMixed small large w hw B hB sb lb z d D S x he

end WastlundGhostMixedLimit
