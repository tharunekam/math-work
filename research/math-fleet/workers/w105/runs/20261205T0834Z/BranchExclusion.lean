import Init

namespace SunBranchExclusion

private theorem square_mod_eight (x : Nat) :
    x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [h]

/-- Whenever eight divides the target, the entire branch with first root one fails. -/
theorem excludes_first_root_one (n u x y : Nat) (hn : n%8=0) :
    n ≠ 1 + u^2 + x^2 + y^2 := by
  intro eq
  rcases square_mod_eight u with hu | hu | hu <;>
    rcases square_mod_eight x with hx | hx | hx <;>
      rcases square_mod_eight y with hy | hy | hy <;> omega

#print axioms excludes_first_root_one

end SunBranchExclusion
