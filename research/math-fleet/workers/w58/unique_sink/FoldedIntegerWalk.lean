import Mathlib

/-! Nonexpansive folded walks on the integer line. A list acts in traversal order. -/

namespace MathFleet.W58.FoldedIntegerWalk

inductive Step
  | shift
  | reflect
  | upper
  | lower

def Step.act : Step → ℤ → ℤ
  | .shift, z => z + 1
  | .reflect, z => -z
  | .upper, z => if 0 ≤ z then z + 1 else -z
  | .lower, z => if 0 ≤ z then -z else z + 1

theorem upper_act (z : ℤ) : Step.upper.act z = max (z + 1) (-z) := by
  rw [Step.act, max_def]
  split_ifs <;> omega

theorem lower_act (z : ℤ) : Step.lower.act z = min (z + 1) (-z) := by
  rw [Step.act, min_def]
  split_ifs <;> omega

/-- Distance measured in integer lattice steps. -/
def gap (x y : ℤ) : ℤ := if x ≤ y then y - x else x - y

theorem gap_eq_abs (x y : ℤ) : gap x y = |x - y| := by
  by_cases h : x ≤ y
  · rw [gap, if_pos h, abs_of_nonpos (by omega : x - y ≤ 0)]
    omega
  · rw [gap, if_neg h, abs_of_nonneg (by omega : 0 ≤ x - y)]


theorem step_nonexpansive (a : Step) (x y : ℤ) :
    gap (a.act x) (a.act y) ≤ gap x y := by
  cases a <;> simp only [Step.act, gap] <;> split_ifs <;> omega

/-- Equality of gaps forces a common affine branch at the two input points. -/
theorem same_branch (a : Step) (x y : ℤ)
    (h : gap (a.act x) (a.act y) = gap x y) :
    (a.act x = x + 1 ∧ a.act y = y + 1) ∨
    (a.act x = -x ∧ a.act y = -y) := by
  cases a with
  | shift => exact Or.inl ⟨rfl, rfl⟩
  | reflect => exact Or.inr ⟨rfl, rfl⟩
  | upper =>
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · exact Or.inl ⟨by simp only [Step.act, if_pos hx],
          by simp only [Step.act, if_pos hy]⟩
      · exfalso
        simp only [Step.act, if_pos hx, if_neg hy, gap] at h
        by_cases hxy : x ≤ y <;> by_cases hf : x + 1 ≤ -y <;>
          simp only [hxy, hf] at h <;> omega
    · by_cases hy : 0 ≤ y
      · exfalso
        simp only [Step.act, if_neg hx, if_pos hy, gap] at h
        by_cases hxy : x ≤ y <;> by_cases hf : -x ≤ y + 1 <;>
          simp only [hxy, hf] at h <;> omega
      · exact Or.inr ⟨by simp only [Step.act, if_neg hx],
          by simp only [Step.act, if_neg hy]⟩
  | lower =>
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · exact Or.inr ⟨by simp only [Step.act, if_pos hx],
          by simp only [Step.act, if_pos hy]⟩
      · exfalso
        simp only [Step.act, if_pos hx, if_neg hy, gap] at h
        by_cases hxy : x ≤ y <;> by_cases hf : -x ≤ y + 1 <;>
          simp only [hxy, hf] at h <;> omega
    · by_cases hy : 0 ≤ y
      · exfalso
        simp only [Step.act, if_neg hx, if_pos hy, gap] at h
        by_cases hxy : x ≤ y <;> by_cases hf : x + 1 ≤ -y <;>
          simp only [hxy, hf] at h <;> omega
      · exact Or.inl ⟨by simp only [Step.act, if_neg hx],
          by simp only [Step.act, if_neg hy]⟩

/-- Along any distance-preserving nondegenerate step this quantity changes parity.
A translation changes its integer coordinate; a reflection reverses its order flag. -/
def pairCode (x y : ℤ) : ℤ := if x < y then x + 1 else x

theorem step_code (a : Step) (x y : ℤ) (hne : x ≠ y)
    (h : gap (a.act x) (a.act y) = gap x y) :
    pairCode (a.act x) (a.act y) % 2 = (pairCode x y + 1) % 2 := by
  rcases same_branch a x y h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rw [hx, hy] <;> unfold pairCode <;> split_ifs <;> omega

def walk : List Step → ℤ → ℤ
  | [], z => z
  | a :: as, z => walk as (a.act z)

theorem walk_nonexpansive (as : List Step) (x y : ℤ) :
    gap (walk as x) (walk as y) ≤ gap x y := by
  induction as generalizing x y with
  | nil => exact le_rfl
  | cons a as ih =>
    exact (ih (a.act x) (a.act y)).trans (step_nonexpansive a x y)

theorem walk_code (as : List Step) (x y : ℤ) (hne : x ≠ y)
    (h : gap (walk as x) (walk as y) = gap x y) :
    pairCode (walk as x) (walk as y) % 2 =
      (pairCode x y + (as.length : ℤ)) % 2 := by
  induction as generalizing x y with
  | nil => simp [walk]
  | cons a as ih =>
    change gap (walk as (a.act x)) (walk as (a.act y)) = gap x y at h
    have hstep := step_nonexpansive a x y
    have htail := walk_nonexpansive as (a.act x) (a.act y)
    have hsame : gap (a.act x) (a.act y) = gap x y := le_antisymm hstep (h ▸ htail)
    have hne' : a.act x ≠ a.act y := by
      intro heq
      rw [heq] at hsame
      unfold gap at hsame
      split_ifs at hsame <;> omega
    have hcode := step_code a x y hne hsame
    calc
      _ = (pairCode (a.act x) (a.act y) + (as.length : ℤ)) % 2 :=
        ih (a.act x) (a.act y) hne' (h.trans hsame.symm)
      _ = (pairCode x y + 1 + (as.length : ℤ)) % 2 :=
        Int.add_emod_eq_add_emod_right (as.length : ℤ) hcode
      _ = _ := by
        apply congrArg (fun t : ℤ => t % 2)
        change pairCode x y + 1 + (as.length : ℤ) =
          pairCode x y + ((as.length + 1 : ℕ) : ℤ)
        omega

/-- Every odd-length folded integer walk fixes at most one point. -/
theorem fixed_unique_of_odd (as : List Step) (hodd : Odd as.length)
    {x y : ℤ} (hx : walk as x = x) (hy : walk as y = y) : x = y := by
  by_contra hne
  have h := walk_code as x y hne (by rw [hx, hy])
  rw [hx, hy] at h
  obtain ⟨k, hk⟩ := hodd
  omega

#print axioms walk_nonexpansive
#print axioms same_branch
#print axioms walk_code
#print axioms fixed_unique_of_odd

end MathFleet.W58.FoldedIntegerWalk
