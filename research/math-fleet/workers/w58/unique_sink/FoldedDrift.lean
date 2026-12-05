import Mathlib

/-! An ordered list of frozen bits defines a real map by composing the
weighted folds w + |z| and w - |z|. Its signed drift completely decides
whether a fixed point exists when the drift is nonzero. -/

noncomputable section

namespace MathFleet.W58.FoldedDrift

structure Letter where
  weight : ℝ
  negative : Bool

def step (a : Letter) (x : ℝ) : ℝ :=
  if a.negative then a.weight - |x| else a.weight + |x|

def increment (a : Letter) : ℝ :=
  if a.negative then -a.weight else a.weight

def walk : List Letter → ℝ → ℝ
  | [], x => x
  | a :: t, x => walk t (step a x)

def budget : List Letter → ℝ
  | [] => 0
  | a :: t => |a.weight| + budget t

def drift : List Letter → ℝ
  | [] => 0
  | a :: t => increment a + drift t

theorem budget_nonneg (t : List Letter) : 0 ≤ budget t := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih => exact add_nonneg (abs_nonneg _) ih

theorem increment_lower (a : Letter) : -|a.weight| ≤ increment a := by
  rcases a with ⟨w, b⟩
  cases b
  · exact neg_abs_le w
  · exact neg_le_neg (le_abs_self w)

theorem step_radius (a : Letter) (x : ℝ) (h : |a.weight| ≤ |x|) :
    |step a x| = |x| + increment a := by
  rcases a with ⟨w, b⟩
  change |w| ≤ |x| at h
  cases b
  · change abs (w + |x|) = |x| + w
    rw [abs_of_nonneg (by linarith [neg_abs_le w] : 0 ≤ w + |x|)]
    exact add_comm _ _
  · change abs (w - |x|) = |x| + -w
    rw [abs_of_nonpos (by linarith [le_abs_self w] : w - |x| ≤ 0)]
    ring

theorem walk_radius (t : List Letter) (x : ℝ) (h : budget t ≤ |x|) :
    |walk t x| = |x| + drift t := by
  induction t generalizing x with
  | nil => simp [walk, drift]
  | cons a t ih =>
    change |a.weight| + budget t ≤ |x| at h
    have hs := step_radius a x (by linarith [budget_nonneg t])
    have ht : budget t ≤ |step a x| := by
      rw [hs]
      linarith [increment_lower a]
    change |walk t (step a x)| = |x| + (increment a + drift t)
    rw [ih _ ht, hs, add_assoc]

theorem step_nonexpansive (a : Letter) (x y : ℝ) : |step a x - step a y| ≤ |x-y| := by
  rcases a with ⟨w, b⟩
  cases b
  · change |(w + |x|) - (w + |y|)| ≤ |x-y|
    rw [show (w + |x|) - (w + |y|) = |x| - |y| by ring]
    exact abs_abs_sub_abs_le x y
  · change |(w - |x|) - (w - |y|)| ≤ |x-y|
    rw [show (w - |x|) - (w - |y|) = -(|x| - |y|) by ring, abs_neg]
    exact abs_abs_sub_abs_le x y

theorem walk_nonexpansive (t : List Letter) (x y : ℝ) : |walk t x - walk t y| ≤ |x-y| := by
  induction t generalizing x y with
  | nil => exact le_rfl
  | cons a t ih => exact (ih (step a x) (step a y)).trans (step_nonexpansive a x y)

theorem walk_continuous (t : List Letter) : Continuous (walk t) := by
  induction t with
  | nil => exact continuous_id
  | cons a t ih =>
    rcases a with ⟨w, b⟩
    cases b
    · exact ih.comp (continuous_const.add continuous_abs)
    · exact ih.comp (continuous_const.sub continuous_abs)

theorem walk_neg_input (a : Letter) (t : List Letter) (x : ℝ) :
    walk (a :: t) (-x) = walk (a :: t) x := by
  simp only [walk, step, abs_neg]

/-- Nonpositive drift suffices, including the case of a fixed interval. -/
theorem fixed_of_drift_nonpos (t : List Letter) (h : drift t ≤ 0) :
    ∃ x, walk t x = x := by
  let R := budget t
  have hR : 0 ≤ R := budget_nonneg t
  have hr : |walk t R| ≤ R := by
    calc
      |walk t R| = |R| + drift t := walk_radius t R (by rw [abs_of_nonneg hR])
      _ ≤ R := by rw [abs_of_nonneg hR]; linarith
  have hl : |walk t (-R)| ≤ R := by
    calc
      |walk t (-R)| = |-R| + drift t := walk_radius t (-R) (by rw [abs_neg, abs_of_nonneg hR])
      _ ≤ R := by rw [abs_neg, abs_of_nonneg hR]; linarith
  obtain ⟨x, _, hx⟩ := exists_mem_uIcc_isFixedPt (walk_continuous t).continuousOn
      (abs_le.mp hl).1 (abs_le.mp hr).2
  exact ⟨x, hx⟩

/-- A positive outgoing drift is incompatible with any finite fixed point. -/
theorem no_fixed_of_drift_pos (t : List Letter) (h : 0 < drift t) :
    ¬ ∃ x, walk t x = x := by
  rintro ⟨x, hx⟩
  cases t with
  | nil => exact (lt_irrefl (0 : ℝ)) h
  | cons a t =>
    let R := budget (a :: t) + |x|
    have hR : 0 ≤ R := add_nonneg (budget_nonneg _) (abs_nonneg _)
    have hbd : budget (a :: t) ≤ |R| := by
      rw [abs_of_nonneg hR]
      dsimp [R]
      linarith [abs_nonneg x]
    have hbase : |x| ≤ R := by
      dsimp [R]
      linarith [budget_nonneg (a :: t)]
    have hrad := walk_radius (a :: t) R hbd
    rw [abs_of_nonneg hR] at hrad
    have hp := walk_nonexpansive (a :: t) R x
    have hm := walk_nonexpansive (a :: t) (-R) x
    rw [hx] at hp hm
    rw [walk_neg_input] at hm
    have hU := (abs_le.mp hp).2
    have hL := (abs_le.mp hm).1
    rw [abs_of_nonneg (by linarith [le_abs_self x] : 0 ≤ R-x)] at hU
    rw [abs_of_nonpos (by linarith [neg_abs_le x] : -R-x ≤ 0)] at hL
    have hh : |walk (a :: t) R| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

theorem fixed_iff_drift_nonpos (t : List Letter) :
    (∃ x, walk t x = x) ↔ drift t ≤ 0 := by
  constructor
  · intro hx
    by_contra! h
    exact no_fixed_of_drift_pos t h hx
  · exact fixed_of_drift_nonpos t

#print axioms walk_radius
#print axioms walk_nonexpansive
#print axioms fixed_iff_drift_nonpos

end MathFleet.W58.FoldedDrift
