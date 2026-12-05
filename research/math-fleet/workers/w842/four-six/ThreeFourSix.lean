import FamilySpec

namespace EricksonFamily.ThreeFourSix

/-- A monochrome triple, a four-point square and a six-point cube subset
have deficits 2, 3 and 8; all edges between distinct blocks have private colors. -/
def Layout (n k : Nat) : Prop :=
  ∃ a b e : Nat, 3*a+4*b+6*e≤n ∧ k+2*a+3*b+8*e=triangle n

theorem no_fourteen (n : Nat) : ¬ Layout n 14 := by
  rintro ⟨a,b,e,cap,total⟩
  have small : n≤7 := by
    by_cases lo : n≤7
    · exact lo
    · have scaled := Nat.mul_le_mul_left n (show 7≤n-1 by omega)
      rw [Nat.mul_comm n 7] at scaled
      unfold triangle at total
      omega
  have nvals : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases nvals with h | h | h | h | h | h | h | h <;> subst n <;> simp [triangle] at total <;> omega

end EricksonFamily.ThreeFourSix
