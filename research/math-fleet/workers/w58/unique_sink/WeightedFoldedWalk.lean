import Mathlib

/-! A real-weighted folded walk cannot fix two distinct points unless
the step weights have a signed sum equal to zero. -/

noncomputable section

namespace MathFleet.W58.WeightedFoldedWalk

inductive Rule
  | translate
  | reflect
  | upper
  | lower

structure Move where
  rule : Rule
  weight : ℝ

def Move.act (a : Move) (z : ℝ) : ℝ :=
  match a.rule with
  | .translate => a.weight + z
  | .reflect => a.weight - z
  | .upper => if 0 ≤ z then a.weight + z else a.weight - z
  | .lower => if 0 ≤ z then a.weight - z else a.weight + z

theorem upper_act (w z : ℝ) : (Move.mk .upper w).act z = w + |z| := by
  change (if 0 ≤ z then w + z else w - z) = w + |z|
  split_ifs with hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_nonpos (by linarith : z ≤ 0), sub_eq_add_neg]

theorem lower_act (w z : ℝ) : (Move.mk .lower w).act z = w - |z| := by
  change (if 0 ≤ z then w - z else w + z) = w - |z|
  split_ifs with hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_nonpos (by linarith : z ≤ 0)]
    ring

def gap (x y : ℝ) : ℝ := if x ≤ y then y - x else x - y

theorem gap_eq_abs (x y : ℝ) : gap x y = |x - y| := by
  by_cases h : x ≤ y
  · rw [gap, if_pos h, abs_of_nonpos (by linarith : x - y ≤ 0)]
    ring
  · rw [gap, if_neg h, abs_of_nonneg (by linarith : 0 ≤ x - y)]

theorem step_nonexpansive (a : Move) (x y : ℝ) :
    gap (a.act x) (a.act y) ≤ gap x y := by
  rcases a with ⟨rule, w⟩
  cases rule with
  | translate =>
    have he : (w + x) - (w + y) = x - y := by ring
    change gap (w + x) (w + y) ≤ gap x y
    calc
      gap (w + x) (w + y) = gap x y := by
        rw [gap_eq_abs, gap_eq_abs, he]
      _ ≤ gap x y := le_rfl
  | reflect =>
    have he : (w - x) - (w - y) = y - x := by ring
    change gap (w - x) (w - y) ≤ gap x y
    calc
      gap (w - x) (w - y) = gap x y := by
        rw [gap_eq_abs, gap_eq_abs, he, abs_sub_comm]
      _ ≤ gap x y := le_rfl
  | upper =>
    have he : (w + |x|) - (w + |y|) = |x| - |y| := by ring
    calc
      (gap ((Move.mk .upper w).act x) ((Move.mk .upper w).act y)) =
          abs (|x| - |y|) := by
        rw [upper_act, upper_act, gap_eq_abs, he]
      _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
      _ = gap x y := (gap_eq_abs x y).symm
  | lower =>
    have he : (w - |x|) - (w - |y|) = |y| - |x| := by ring
    calc
      (gap ((Move.mk .lower w).act x) ((Move.mk .lower w).act y)) =
          abs (|x| - |y|) := by
        rw [lower_act, lower_act, gap_eq_abs, he, abs_sub_comm]
      _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
      _ = gap x y := (gap_eq_abs x y).symm

/-- Equality in the reverse triangle inequality places the two inputs on a
common closed half-line. Zero belongs to either affine branch. -/
private theorem abs_same_sign (x y : ℝ)
    (h : abs (|x| - |y|) = |x - y|) :
    (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · exact Or.inl ⟨hx, hy⟩
    · have hy' : y ≤ 0 := le_of_not_ge hy
      have hxy : 0 ≤ x - y := by linarith
      rw [abs_of_nonneg hx, abs_of_nonpos hy', abs_of_nonneg hxy] at h
      by_cases hs : 0 ≤ x - -y
      · rw [abs_of_nonneg hs] at h
        exfalso
        linarith
      · rw [abs_of_nonpos (le_of_not_ge hs)] at h
        exact Or.inr ⟨by linarith, hy'⟩
  · have hx' : x ≤ 0 := le_of_not_ge hx
    by_cases hy : 0 ≤ y
    · have hxy : x - y ≤ 0 := by linarith
      rw [abs_of_nonpos hx', abs_of_nonneg hy, abs_of_nonpos hxy] at h
      by_cases hs : 0 ≤ -x - y
      · rw [abs_of_nonneg hs] at h
        exact Or.inr ⟨hx', by linarith⟩
      · rw [abs_of_nonpos (le_of_not_ge hs)] at h
        exfalso
        linarith
    · exact Or.inr ⟨hx', le_of_not_ge hy⟩

theorem same_branch (a : Move) (x y : ℝ)
    (h : gap (a.act x) (a.act y) = gap x y) :
    (a.act x = a.weight + x ∧ a.act y = a.weight + y) ∨
    (a.act x = a.weight - x ∧ a.act y = a.weight - y) := by
  rcases a with ⟨rule, w⟩
  cases rule with
  | translate => exact Or.inl ⟨rfl, rfl⟩
  | reflect => exact Or.inr ⟨rfl, rfl⟩
  | upper =>
    have he : (w + |x|) - (w + |y|) = |x| - |y| := by ring
    have hh : abs (|x| - |y|) = |x - y| := by
      simpa only [upper_act, gap_eq_abs, he] using h
    rcases abs_same_sign x y hh with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨by rw [upper_act, abs_of_nonneg hx],
        by rw [upper_act, abs_of_nonneg hy]⟩
    · exact Or.inr ⟨by rw [upper_act, abs_of_nonpos hx, sub_eq_add_neg],
        by rw [upper_act, abs_of_nonpos hy, sub_eq_add_neg]⟩
  | lower =>
    have he : (w - |x|) - (w - |y|) = |y| - |x| := by ring
    have hh : abs (|x| - |y|) = |x - y| := by
      simpa only [lower_act, gap_eq_abs, he, abs_sub_comm] using h
    rcases abs_same_sign x y hh with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inr ⟨by rw [lower_act, abs_of_nonneg hx],
        by rw [lower_act, abs_of_nonneg hy]⟩
    · exact Or.inl ⟨by rw [lower_act, abs_of_nonpos hx, sub_neg_eq_add],
        by rw [lower_act, abs_of_nonpos hy, sub_neg_eq_add]⟩

def walk : List Move → ℝ → ℝ
  | [], z => z
  | a :: as, z => walk as (a.act z)

theorem walk_nonexpansive (as : List Move) (x y : ℝ) :
    gap (walk as x) (walk as y) ≤ gap x y := by
  induction as generalizing x y with
  | nil => exact le_rfl
  | cons a as ih =>
    exact (ih (a.act x) (a.act y)).trans (step_nonexpansive a x y)

/-- Each list entry occurs once with an independently chosen sign. -/
inductive SignedSum : List ℝ → ℝ → Prop
  | nil : SignedSum [] 0
  | plus {ws : List ℝ} {s : ℝ} (w : ℝ) (h : SignedSum ws s) :
      SignedSum (w :: ws) (s + w)
  | minus {ws : List ℝ} {s : ℝ} (w : ℝ) (h : SignedSum ws s) :
      SignedSum (w :: ws) (s - w)

/-- On a distance-preserving pair the whole walk follows a common affine
isometry. Its constant is a signed sum of all weights. -/
theorem shared_affine (as : List Move) (x y : ℝ)
    (h : gap (walk as x) (walk as y) = gap x y) :
    ∃ c, SignedSum (as.map Move.weight) c ∧
      ((walk as x = c + x ∧ walk as y = c + y) ∨
       (walk as x = c - x ∧ walk as y = c - y)) := by
  induction as generalizing x y with
  | nil =>
    exact ⟨0, SignedSum.nil, Or.inl ⟨(zero_add x).symm, (zero_add y).symm⟩⟩
  | cons a as ih =>
    change gap (walk as (a.act x)) (walk as (a.act y)) = gap x y at h
    have hstep := step_nonexpansive a x y
    have htail := walk_nonexpansive as (a.act x) (a.act y)
    have hs : gap (a.act x) (a.act y) = gap x y := le_antisymm hstep (h ▸ htail)
    have branch := same_branch a x y hs
    rcases ih (a.act x) (a.act y) (h.trans hs.symm) with ⟨c, hc, endpoint⟩
    simp only [walk, List.map_cons]
    rcases endpoint with ⟨fx, fy⟩ | ⟨fx, fy⟩
    · refine ⟨c + a.weight, SignedSum.plus a.weight hc, ?_⟩
      rcases branch with ⟨bx, by'⟩ | ⟨bx, by'⟩
      · exact Or.inl ⟨by linarith only [fx, bx], by linarith only [fy, by']⟩
      · exact Or.inr ⟨by linarith only [fx, bx], by linarith only [fy, by']⟩
    · refine ⟨c - a.weight, SignedSum.minus a.weight hc, ?_⟩
      rcases branch with ⟨bx, by'⟩ | ⟨bx, by'⟩
      · exact Or.inr ⟨by linarith only [fx, bx], by linarith only [fy, by']⟩
      · exact Or.inl ⟨by linarith only [fx, bx], by linarith only [fy, by']⟩

theorem walk_zero_signed (as : List Move) :
    SignedSum (as.map Move.weight) (walk as 0) := by
  rcases shared_affine as 0 0 (by simp [gap]) with ⟨c, hc, endpoint⟩
  have hz : walk as 0 = c := by
    rcases endpoint with ⟨hx, _⟩ | ⟨hx, _⟩ <;> simpa using hx
  rw [hz]
  exact hc

theorem fixed_unique (as : List Move) (hn : ¬ SignedSum (as.map Move.weight) 0)
    {x y : ℝ} (hx : walk as x = x) (hy : walk as y = y) : x = y := by
  rcases shared_affine as x y (by rw [hx, hy]) with ⟨c, hc, endpoint⟩
  rcases endpoint with ⟨fx, _⟩ | ⟨fx, fy⟩
  · have hc0 : c = 0 := by linarith only [fx, hx]
    exact (hn (hc0 ▸ hc)).elim
  · linarith only [fx, fy, hx, hy]

#print axioms walk_nonexpansive
#print axioms shared_affine
#print axioms walk_zero_signed
#print axioms fixed_unique

end MathFleet.W58.WeightedFoldedWalk
