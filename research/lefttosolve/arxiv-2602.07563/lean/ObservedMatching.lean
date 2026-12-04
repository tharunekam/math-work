import MatchingPadding

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundObservedMatching

variable {K R C : Type*} [Fintype K]

/-- A candidate uses exactly one previously unknown row. That row's identity
in the template is immaterial once its column's minimum has been observed. -/
abbrev Template (K R C : Type*) (U : Set R) :=
  {t : (K ↪ R) × (K ↪ C) × K //
    t.1 t.2.2 ∉ U ∧ ∀ i, i ≠ t.2.2 → t.1 i ∈ U}

abbrev Rows {U : Set R} (s : Template K R C U) := s.val.1
abbrev Cols {U : Set R} (s : Template K R C U) := s.val.2.1
abbrev newSlot {U : Set R} (s : Template K R C U) := s.val.2.2
abbrev newCol {U : Set R} (s : Template K R C U) := Cols s (newSlot s)

abbrev Information (U : Set R) (C : Type*) := (↥U → C → ℝ) × (C → ℝ)

def reported {U : Set R} (v : Information U C) (y : R) (c : C) : ℝ := by
  classical
  exact if h : y ∈ U then v.1 ⟨y,h⟩ c else v.2 c

theorem measurableReported {U : Set R} (y : R) (c : C) :
    Measurable (fun v : Information U C => reported v y c) := by
  classical
  by_cases h : y ∈ U
  · simp only [reported, dif_pos h]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [reported, dif_neg h]
    exact (measurable_pi_apply _).comp measurable_snd

def smallTest (r₀ : K ↪ R) (c₀ : K ↪ C) (v : Information (range r₀) C) : Prop :=
  ∀ (r : K ↪ R) (c : K ↪ C) (j : K), (∀ i, i ≠ j → r i ∈ range r₀) →
    (∑ i, v.1 ⟨r₀ i, ⟨i,rfl⟩⟩ (c₀ i)) ≤ ∑ i, reported v (r i) (c i)

theorem measurableSmallTest [Fintype R] [Fintype C] (r₀ : K ↪ R) (c₀ : K ↪ C) :
    MeasurableSet {v | smallTest r₀ c₀ v} := by
  classical
  unfold smallTest
  simp_rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro r
  apply MeasurableSet.iInter
  intro c
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  apply measurableSet_le
  · apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · apply Finset.measurable_sum
    intro i _
    exact measurableReported _ _

theorem smallOptimality [Fintype C] [Nonempty K] (r₀ : K ↪ R) (c₀ : K ↪ C)
    (w : R → C → ℝ) (pick : C → R)
    (ho : ∀ c, pick c ∉ range r₀) (hm : ∀ c y, y ∉ range r₀ → w (pick c) c ≤ w y c) :
    smallTest r₀ c₀ ((fun y c => w y.val c),fun c => w (pick c) c) ↔
      ∀ (r : K ↪ R) (c : K ↪ C), (∑ i, w (r₀ i) (c₀ i)) ≤ ∑ i, w (r i) (c i) := by
  classical
  have eqn (y : R) (c : C) :
      reported ((fun y : ↥(range r₀) => fun c => w y.val c),fun c => w (pick c) c) y c =
        WastlundGhostLocality.reduced w (range r₀) pick y c := by
    by_cases h : y ∈ range r₀ <;> simp [reported,WastlundGhostLocality.reduced,h]
  simpa only [smallTest, eqn] using
    (WastlundMatchingPadding.knownRowsOptimality r₀ c₀ w pick ho hm).symm

def price {U : Set R} (s : Template K R C U) (v : Information U C) : ℝ := by
  classical
  exact ∑ i, if h : Rows s i ∈ U then v.1 ⟨Rows s i,h⟩ (Cols s i) else v.2 (Cols s i)

theorem measurablePrice {U : Set R} (s : Template K R C U) : Measurable (price s) := by
  classical
  unfold price
  apply Finset.measurable_sum
  intro i _
  by_cases h : Rows s i ∈ U
  · simp only [dif_pos h]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [dif_neg h]
    exact (measurable_pi_apply _).comp measurable_snd

def fill {U : Set R} (s : Template K R C U) (pick : C → R) (ho : ∀ c, pick c ∉ U) : K ↪ R := by
  classical
  let v (i : K) := if i = newSlot s then pick (newCol s) else Rows s i
  refine ⟨v, ?_⟩
  intro i j h
  by_cases hi : i = newSlot s <;> by_cases hj : j = newSlot s
  · exact hi.trans hj.symm
  · have e : pick (newCol s) = Rows s j := by simpa [v,hi,hj] using h
    exact (ho _ (e.symm ▸ s.property.2 j hj)).elim
  · have e : Rows s i = pick (newCol s) := by simpa [v,hi,hj] using h
    exact (ho _ (e ▸ s.property.2 i hi)).elim
  · exact (Rows s).injective (by simpa [v,hi,hj] using h)

theorem fill_apply {U : Set R} (s : Template K R C U) (pick : C → R)
    (ho : ∀ c, pick c ∉ U) (i : K) [DecidableEq K] :
    fill s pick ho i = if i = newSlot s then pick (newCol s) else Rows s i := by
  classical
  have h₀ : fill s pick ho i =
      @ite R (i = newSlot s) (Classical.propDecidable _) (pick (newCol s)) (Rows s i) := rfl
  rw [h₀]
  by_cases hi : i = newSlot s <;> simp only [hi,if_true,if_false]

theorem fillPrice {U : Set R} (s : Template K R C U) (w : R → C → ℝ)
    (pick : C → R) (ho : ∀ c, pick c ∉ U) :
    (∑ i, w (fill s pick ho i) (Cols s i)) =
      price s ((fun y c => w y.val c),fun c => w (pick c) c) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = newSlot s
  · subst i
    simp [fill_apply, s.property.1]
  · simp [fill_apply, hi, s.property.2 i hi]

theorem priceLe {U : Set R} (s : Template K R C U) (w : R → C → ℝ) (pick : C → R)
    (hm : ∀ c y, y ∉ U → w (pick c) c ≤ w y c) :
    price s ((fun y c => w y.val c),fun c => w (pick c) c) ≤ ∑ i, w (Rows s i) (Cols s i) := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases h : Rows s i ∈ U
  · simp [h]
  · simpa [h] using hm (Cols s i) (Rows s i) h

/-- If an actual optimum has precisely one new row, minimizing the observable
template price produces an actual optimal matching with the chosen new column. -/
theorem realizeOptimal {U : Set R} (opt sel : Template K R C U) (w : R → C → ℝ) (pick : C → R)
    (ho : ∀ c, pick c ∉ U) (hm : ∀ c y, y ∉ U → w (pick c) c ≤ w y c)
    (hopt : ∀ (r : K ↪ R) (c : K ↪ C), (∑ i, w (Rows opt i) (Cols opt i)) ≤ ∑ i, w (r i) (c i))
    (hsel : price sel ((fun y c => w y.val c),fun c => w (pick c) c) ≤
      price opt ((fun y c => w y.val c),fun c => w (pick c) c)) :
    (∑ i, w (fill sel pick ho i) (Cols sel i)) = ∑ i, w (Rows opt i) (Cols opt i) := by
  apply le_antisymm _ (hopt _ _)
  rw [fillPrice]
  exact hsel.trans (priceLe opt w pick hm)


def support (r : K ↪ R) (c : K ↪ C) : Finset (R × C) := by
  classical
  exact Finset.univ.image fun i => (r i,c i)

theorem supportCost (r : K ↪ R) (c : K ↪ C) (w : R → C → ℝ) :
    (∑ e ∈ support r c, w e.1 e.2) = ∑ i, w (r i) (c i) := by
  classical
  exact Finset.sum_image (fun i _ j _ h => r.injective (congrArg Prod.fst h))

/-- On a board with no physical ties, the observable template's distinguished
winner is the actual new edge of every optimal enlarged matching. -/
theorem selectedEdge {U : Set R} (opt sel : Template K R C U) (w : R → C → ℝ) (pick : C → R)
    (ho : ∀ c, pick c ∉ U) (hm : ∀ c y, y ∉ U → w (pick c) c ≤ w y c)
    (ht : ∀ (r : K ↪ R) (c : K ↪ C),
      (∑ i, w (r i) (c i)) = ∑ i, w (Rows opt i) (Cols opt i) →
      support r c = support (Rows opt) (Cols opt))
    (hopt : ∀ (r : K ↪ R) (c : K ↪ C), (∑ i, w (Rows opt i) (Cols opt i)) ≤ ∑ i, w (r i) (c i))
    (hsel : price sel ((fun y c => w y.val c),fun c => w (pick c) c) ≤
      price opt ((fun y c => w y.val c),fun c => w (pick c) c)) :
    (pick (newCol sel), newCol sel) = (Rows opt (newSlot opt), newCol opt) := by
  classical
  have hcost := realizeOptimal opt sel w pick ho hm hopt hsel
  have he := ht _ _ hcost
  have mem : (pick (newCol sel),newCol sel) ∈ support (Rows opt) (Cols opt) := by
    rw [← he]
    apply Finset.mem_image.mpr
    exact ⟨newSlot sel, Finset.mem_univ _, by simp [fill_apply]⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
  have hslot : i = newSlot opt := by
    by_contra h
    have row : Rows opt i = pick (newCol sel) := congrArg Prod.fst hi
    exact ho _ (row ▸ opt.property.2 i h)
  subst i
  exact hi.symm

section Minimum
variable {A L Z : Type*}

/-- Finite minimization carries any column label of the winning candidate. -/
def choose (base : A) (score : A → ℝ) (label : A → L) : List A → ℝ × L
  | [] => (score base, label base)
  | x :: xs =>
    let tail := choose base score label xs
    if score x ≤ tail.1 then (score x,label x) else tail

theorem chooseAttains (base : A) (score : A → ℝ) (label : A → L) (xs : List A) :
    ∃ x ∈ base::xs, choose base score label xs = (score x,label x) := by
  induction xs with
  | nil => exact ⟨base,by simp,rfl⟩
  | cons x xs ih =>
    by_cases h : score x ≤ (choose base score label xs).1
    · exact ⟨x, by simp, by simp [choose,h]⟩
    · obtain ⟨y,hy,he⟩ := ih
      exact ⟨y, by simp only [List.mem_cons] at hy ⊢; tauto, by simpa [choose,h] using he⟩

theorem chooseLeast (base : A) (score : A → ℝ) (label : A → L) (xs : List A)
    (y : A) (hy : y ∈ base::xs) : (choose base score label xs).1 ≤ score y := by
  induction xs with
  | nil => simp only [List.mem_singleton] at hy; simpa [choose,hy]
  | cons x xs ih =>
    by_cases e : y = x
    · subst y
      by_cases h : score x ≤ (choose base score label xs).1
      · simp [choose,h]
      · simpa [choose,h] using (le_of_not_ge h)
    · have hy' : y ∈ base::xs := by simp only [List.mem_cons] at hy ⊢; tauto
      have ht := ih hy'
      by_cases h : score x ≤ (choose base score label xs).1
      · simpa [choose,h] using h.trans ht
      · simpa [choose,h] using ht

theorem measurableChoice [MeasurableSpace Z] [MeasurableSpace L] (base : A)
    (score : A → Z → ℝ) (hm : ∀ i, Measurable (score i)) (label : A → L) (xs : List A) :
    Measurable (fun z => choose base (fun i => score i z) label xs) := by
  induction xs with
  | nil => exact (hm base).prodMk measurable_const
  | cons x xs ih =>
    exact Measurable.ite (measurableSet_le (hm x) (measurable_fst.comp ih))
      ((hm x).prodMk measurable_const) ih

end Minimum

end WastlundObservedMatching
