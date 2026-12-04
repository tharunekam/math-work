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
  have hr : Measurable (fun x => D⁻¹ • recorded F w x z d) :=
    (continuous_const_smul (D⁻¹)).measurable.comp (measurableRecorded F w z d)
  exact Measurable.ite hn hr measurable_const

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

/-- The quantitative ghost expansion applied to the physical matching
statistic, after division by its fixed ordinary-board exponential bound. -/
theorem matchingExpansion (F : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (base : Finset (Edge R C)) (hbase : base ∈ F)
    (hn : enabled (∅ : Set C) base) (q B : ℝ) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hB : 0 ≤ B)
    (hp : amount w (fun _ => 0) base ≤ q*B) (h : ℝ) (hh : 0 < h) (z : ℂ) (d : ℕ) :
    let D := Real.exp ((max z.re 0*q)*B)
    let Y := readValue F w z d D
    let V := fun (S : Finset C) (v : S → ℝ) =>
      readValue (F ∩ {s | enabled (S : Set C) s}) w z d D (fill S B v)
    ‖(h^d)⁻¹ • (∫ x, Y x ∂law C h) -
       ∑ S ∈ (Finset.univ : Finset C).powersetCard d, ∫ v in cube (↥S) B, V S v‖ ≤
      h* B^(d+1) * ((Fintype.card C : ℝ) * ((Fintype.card C).choose d : ℝ) +
        ((Fintype.card C).choose (d+1) : ℝ)) := by
  classical
  let D := Real.exp ((max z.re 0*q)*B)
  have every (S : Set C) (x : C → ℝ) :=
    feasibleEvery F w base hbase hn (q*B) hp S x
  have feasible (x : C → ℝ) : ∃ t ∈ F, amount w x t ≤ q*B := by
    obtain ⟨t,ht,hp'⟩ := every univ x
    exact ⟨t,ht.1,hp'⟩
  have feasibleB (x : C → ℝ) : ∃ t ∈ F, amount w x t ≤ B := by
    obtain ⟨t,ht,hp'⟩ := feasible x
    exact ⟨t,ht,hp'.trans (by nlinarith)⟩
  apply WastlundGhostLimit.expansion hh hB d (readValue F w z d D)
    (measurableRead F w z d D) (readBound F w hw q B hq hB feasible z d)
  · intro S
    exact (measurableRead _ w z d D).comp (measurableFill S B)
  · intro S v _
    exact readBound _ w hw q B hq hB (every (S : Set C)) z d _
  · intro x hsmall
    by_cases hx : ∀ c, 0 ≤ x c
    · simp only [readValue,if_pos hx]
      rw [noCheap hw hx B (feasibleB x) z d hsmall,smul_zero]
    · simp [readValue,hx]
  · intro S _ x hS
    exact exactRead F w hw B hB feasibleB z d D S x hS

end WastlundGhostStatisticLimit
