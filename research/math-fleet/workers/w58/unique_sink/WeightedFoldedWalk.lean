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
  cases rule <;> simp only [Move.act, gap] <;> split_ifs <;> linarith

theorem same_branch (a : Move) (x y : ℝ)
    (h : gap (a.act x) (a.act y) = gap x y) :
    (a.act x = a.weight + x ∧ a.act y = a.weight + y) ∨
    (a.act x = a.weight - x ∧ a.act y = a.weight - y) := by
  rcases a with ⟨rule, w⟩
  cases rule <;> simp only [Move.act, gap] at h ⊢ <;> split_ifs at * <;>
    first | left; constructor <;> linarith | right; constructor <;> linarith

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
