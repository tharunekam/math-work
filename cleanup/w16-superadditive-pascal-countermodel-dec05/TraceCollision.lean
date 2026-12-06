import Mathlib

namespace W16TraceCollision

/-- A finite histogram's second moment counts ordered weighted collisions. -/
theorem weighted_collision {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (w : α → ℕ) :
    (∑ b : β, (∑ a : α, if f a = b then w a else 0)^2) =
      ∑ a : α, ∑ a' : α, if f a = f a' then w a * w a' else 0 := by
  classical
  calc
    _ = ∑ b : β, ∑ a : α, ∑ a' : α,
        (if f a = b then w a else 0) * (if f a' = b then w a' else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = ∑ a : α, ∑ b : β, ∑ a' : α,
        (if f a = b then w a else 0) * (if f a' = b then w a' else 0) :=
      Finset.sum_comm
    _ = ∑ a : α, ∑ a' : α, ∑ b : β,
        (if f a = b then w a else 0) * (if f a' = b then w a' else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro a' _
      rw [Finset.sum_eq_single (f a)]
      · by_cases e : f a = f a'
        · simp [e]
        · have ee : f a' ≠ f a := Ne.symm e
          simp [e, ee]
      · intro b _ h
        simp [Ne.symm h]
      · simp

/-- Good-row agreement bound from the signed pair identity. -/
theorem good_agreement (n s h delta q1 q2 a H : ℤ)
    (ha : a = 1 ∨ a = -1) (hd : 0 ≤ delta)
    (h1 : |q1| ≤ h) (h2 : |q2| ≤ h)
    (hid : 2*H-(n-2) = s-1-4*delta-a*(q1+q2)) :
    2*H ≤ n-2+max 0 (s+2*h-1) := by
  have p1 : q1 ≤ h := (le_abs_self q1).trans h1
  have p2 : q2 ≤ h := (le_abs_self q2).trans h2
  have m1 : -q1 ≤ h := (neg_le_abs q1).trans h1
  have m2 : -q2 ≤ h := (neg_le_abs q2).trans h2
  have hm : s+2*h-1 ≤ max 0 (s+2*h-1) := le_max_right _ _
  rcases ha with hs | hs <;> rw [hs] at hid <;> omega

end W16TraceCollision

#print axioms W16TraceCollision.weighted_collision
#print axioms W16TraceCollision.good_agreement
