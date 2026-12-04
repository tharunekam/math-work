import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open scoped BigOperators

namespace W38.SingerWindows

variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T]

/-- `B i` is the set of translations at which offset `i` is marked. -/
def score (B : I → Finset T) (f : I → ℝ) (t : T) : ℝ :=
  ∑ i, (if t ∈ B i then (1 : ℝ) else 0) * f i

/-- An incidence count with arbitrary real weights on offsets. -/
theorem sum_score (B : I → Finset T) (k : ℕ)
    (hsize : ∀ i, (B i).card = k + 1) (f : I → ℝ) :
    ∑ t, score B f t = ((k : ℝ) + 1) * ∑ i, f i := by
  classical
  unfold score
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_ite_mem_eq]
  simp [hsize]

/-- Exact uncentered correlation for a symmetric design with pair multiplicity one. -/
theorem score_gram (B : I → Finset T) (k : ℕ)
    (hsize : ∀ i, (B i).card = k + 1)
    (hpair : ∀ i j, i ≠ j → ((B i) ∩ (B j)).card = 1) (f g : I → ℝ) :
    (∑ t, score B f t * score B g t) =
      (k : ℝ) * (∑ i, f i * g i) + (∑ i, f i) * (∑ i, g i) := by
  classical
  let b : T → I → ℝ := fun t i => if t ∈ B i then 1 else 0
  have hcommon (i j : I) : (∑ t, b t i * b t j) =
      (if i = j then (k : ℝ) else 0) + 1 := by
    calc
      _ = ∑ t, if t ∈ B i ∩ B j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        by_cases hi : t ∈ B i <;> by_cases hj : t ∈ B j <;> simp [b, hi, hj]
      _ = (((B i ∩ B j).card : ℕ) : ℝ) := by
        rw [Finset.sum_ite_mem_eq]
        simp
      _ = _ := by
        by_cases h : i = j
        · subst j
          simp [hsize]
        · simp [h, hpair i j h]
  have expand (t : T) : score B f t * score B g t =
      ∑ i, ∑ j, (b t i * b t j) * (f i * g j) := by
    change (∑ i, b t i * f i) * (∑ j, b t j * g j) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc
    _ = ∑ i, ∑ j, (∑ t, b t i * b t j) * (f i * g j) := by
      simp_rw [expand]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = (∑ i, ∑ j, (if i = j then (k : ℝ) else 0) * (f i * g j)) +
        (∑ i, ∑ j, f i * g j) := by
      simp_rw [hcommon, add_mul, one_mul, Finset.sum_add_distrib]
    _ = _ := by
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [ite_mul]
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]

/-- Full cross-window covariance, multiplied by the number of translates.
    The Singer parameter relation removes the constant component exactly. -/
theorem centered_score_gram (B : I → Finset T) (k : ℕ)
    (hsize : ∀ i, (B i).card = k + 1)
    (hpair : ∀ i j, i ≠ j → ((B i) ∩ (B j)).card = 1)
    (hparam : Fintype.card T = k^2 + k + 1) (f g : I → ℝ) :
    (Fintype.card T : ℝ) * (∑ t, score B f t * score B g t) -
      (∑ t, score B f t) * (∑ t, score B g t) =
      (k : ℝ) * ((Fintype.card T : ℝ) * (∑ i, f i * g i) -
        (∑ i, f i) * (∑ i, g i)) := by
  rw [score_gram B k hsize hpair f g, sum_score B k hsize f,
    sum_score B k hsize g, hparam]
  push_cast
  ring

section CyclicTranslation

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

def translatedColumn (D : Finset G) (i : G) : Finset G := D.image (fun d => d - i)

omit [Fintype G] in
theorem mem_translatedColumn (D : Finset G) (i t : G) :
    t ∈ translatedColumn D i ↔ t + i ∈ D := by
  unfold translatedColumn
  constructor
  · intro ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
    simpa using hd
  · intro ht
    exact Finset.mem_image.mpr ⟨t+i, ht, by simp⟩

omit [Fintype G] in
theorem translatedColumn_card (D : Finset G) (i : G) :
    (translatedColumn D i).card = D.card := by
  unfold translatedColumn
  apply Finset.card_image_of_injective
  intro a c h
  simpa using congrArg (fun x : G => x + i) h

/-- Every nonzero group difference occurs in exactly one ordered pair of marks. -/
def perfectDifferences (D : Finset G) : Prop :=
  ∀ δ : G, δ ≠ 0 → ∃! a : G, a ∈ D ∧ a + δ ∈ D

omit [Fintype G] in
theorem translatedColumn_pair (D : Finset G) (hD : perfectDifferences D)
    (i j : G) (hij : i ≠ j) :
    (translatedColumn D i ∩ translatedColumn D j).card = 1 := by
  obtain ⟨a, ⟨ha, ha'⟩, huniq⟩ := hD (j-i) (sub_ne_zero.mpr hij.symm)
  apply Finset.card_eq_one.mpr
  refine ⟨a-i, ?_⟩
  ext t
  simp only [Finset.mem_inter, mem_translatedColumn, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, hj⟩
    have hj' : (t+i) + (j-i) ∈ D := by
      rwa [show (t+i)+(j-i) = t+j by abel]
    have heq := huniq (t+i) ⟨hi, hj'⟩
    exact (eq_sub_iff_add_eq).mpr heq
  · rintro rfl
    refine ⟨by simpa using ha, ?_⟩
    rwa [show a-i+j = a+(j-i) by abel]

/-- Centered correlations for all real test functions on all translations of a
    perfect difference set. Indicator functions give windows of any lengths and lags. -/
theorem perfect_difference_window_correlation (D : Finset G) (k : ℕ)
    (hD : perfectDifferences D) (hsize : D.card = k + 1)
    (hparam : Fintype.card G = k^2 + k + 1) (f g : G → ℝ) :
    (Fintype.card G : ℝ) * (∑ t, score (translatedColumn D) f t *
      score (translatedColumn D) g t) -
      (∑ t, score (translatedColumn D) f t) * (∑ t, score (translatedColumn D) g t) =
      (k : ℝ) * ((Fintype.card G : ℝ) * (∑ i, f i * g i) -
        (∑ i, f i) * (∑ i, g i)) := by
  apply centered_score_gram _ k _ (translatedColumn_pair D hD) hparam
  intro i
  rw [translatedColumn_card, hsize]

end CyclicTranslation
end W38.SingerWindows
