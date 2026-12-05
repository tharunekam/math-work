import WeightedSinkProfile

/-! Removing ties in a finite signed optimization problem requires perturbing
just one axis. Exact attainment for all generic weights therefore implies it
for all real weights, including zero and repeated coordinates. -/

open Finset
open scoped BigOperators Classical
noncomputable section

namespace MathFleet.W58.SinkPerturb

open MathFleet.W58.SinkOutmap MathFleet.W58.WeightedSinkProfile

private theorem small {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ s, f x ≠ 0 → t < |f x| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t, ht, hs⟩ := ih
    by_cases hz : f a = 0
    · refine ⟨t, ht, ?_⟩
      intro x hx h
      rcases mem_insert.mp hx with rfl | hx
      · exact (h hz).elim
      · exact hs x hx h
    · let u := min t (|f a| / 2)
      have hp : 0 < |f a| := abs_pos.mpr hz
      refine ⟨u, lt_min ht (by linarith), ?_⟩
      intro x hx h
      rcases mem_insert.mp hx with rfl | hx
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (hs x hx h)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shift (a : ι → ℝ) (i : ι) (t : ℝ) (j : ι) : ℝ :=
  a j + if j = i then t else 0

theorem score_shift (a : ι → ℝ) (i : ι) (t : ℝ) (y : Cube ι) :
    score (shift a i t) y = score a y + t * bitSign (y i) := by
  calc
    _ = ∑ j, (a j * bitSign (y j) + if j = i then t * bitSign (y j) else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases he : j = i <;> simp [shift, he, add_mul]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [score]

theorem remove_ties (a : ι → ℝ) (i : ι) :
    ∃ b : ι → ℝ, (∀ y, score b y ≠ 0) ∧
      (∀ y, 0 < score a y → 0 < score b y) ∧
      (∀ y, score a y < 0 → score b y < 0) := by
  obtain ⟨t, ht, hsmall⟩ := small (univ : Finset (Cube ι)) (score a)
  let b := shift a i t
  have hmove (y : Cube ι) : score b y = score a y + t * bitSign (y i) :=
    score_shift a i t y
  have hp (y : Cube ι) (hy : 0 < score a y) : 0 < score b y := by
    have h := hsmall y (mem_univ _) (ne_of_gt hy)
    rw [abs_of_pos hy] at h
    rw [hmove]
    cases y i <;> simp [bitSign] <;> linarith
  have hn (y : Cube ι) (hy : score a y < 0) : score b y < 0 := by
    have h := hsmall y (mem_univ _) (ne_of_lt hy)
    rw [abs_of_neg hy] at h
    rw [hmove]
    cases y i <;> simp [bitSign] <;> linarith
  refine ⟨b, ?_, hp, hn⟩
  intro y
  rcases lt_trichotomy (score a y) 0 with h | h | h
  · exact ne_of_lt (hn y h)
  · rw [hmove, h, zero_add]
    cases y i <;> simp [bitSign, ne_of_gt ht]
  · exact ne_of_gt (hp y h)

theorem exact_of_generic (i : ι)
    (hgeneric : ∀ a : ι → ℝ, (∀ y, score a y ≠ 0) →
      ∃ F : Cube ι → Cube ι, Separates F ∧
        (∑ j, a j * rowTotal F j) = ∑ y : Cube ι, |score a y|) (a : ι → ℝ) :
    ∃ F : Cube ι → Cube ι, Separates F ∧
      (∑ j, a j * rowTotal F j) = ∑ y : Cube ι, |score a y| := by
  obtain ⟨b, hb, hpos, hneg⟩ := remove_ties a i
  obtain ⟨F, hF, hval⟩ := hgeneric b hb
  refine ⟨F, hF, (weighted_eq_iff hF a).mpr ?_⟩
  intro x
  have hx := (weighted_eq_iff hF b).mp hval x
  by_cases par : Even (weight x)
  · simp only [vertexSign, par, if_true, one_mul] at hx ⊢
    by_contra! h
    exact (not_lt_of_ge hx) (hneg _ h)
  · simp only [vertexSign, par, if_false, neg_one_mul] at hx ⊢
    by_contra! h
    have hp : 0 < score a (F x) := by linarith
    have := hpos (F x) hp
    linarith

#print axioms remove_ties
#print axioms exact_of_generic

end MathFleet.W58.SinkPerturb
