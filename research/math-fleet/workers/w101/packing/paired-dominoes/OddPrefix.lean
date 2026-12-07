import Mathlib

namespace W101.OddPrefix

def signedScale (positive : Bool) (n : ℕ) : ℤ :=
  if positive then (n : ℤ) else -(n : ℤ)

theorem required_broken_pair (m j : ℕ) (a b c : Bool)
    (balanced : signedScale a j + signedScale b j + signedScale c (m+1) = 0) :
    m+1 = 2*j := by
  cases a <;> cases b <;> cases c <;> simp [signedScale] at balanced <;> omega

/-- When three nonzero contributions balance independently in each class,
all three belong to the same class. A class records the board and orientation. -/
theorem same_class_of_three {α : Type*} [DecidableEq α] (a b c : α)
    (u v w : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (balanced : ∀ x : α, (if a=x then u else 0) + (if b=x then v else 0) +
      (if c=x then w else 0) = 0) : a=b ∧ b=c := by
  by_cases hab : a=b
  · subst b
    by_cases hac : a=c
    · exact ⟨rfl, hac⟩
    · have bad := balanced c
      simp [hac] at bad
      exact False.elim (hw bad)
  · by_cases hac : a=c
    · subst c
      have bad := balanced b
      simp [hab] at bad
      exact False.elim (hv bad)
    · have bad := balanced a
      have hba : b ≠ a := Ne.symm hab
      have hca : c ≠ a := Ne.symm hac
      simp [hba,hca] at bad
      exact False.elim (hu bad)

#print axioms required_broken_pair
#print axioms same_class_of_three

end W101.OddPrefix
