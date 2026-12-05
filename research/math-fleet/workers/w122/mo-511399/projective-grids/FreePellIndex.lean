import Init.Data.Nat.Lemmas
import Init.Data.Int.Lemmas

namespace W122.FreePellIndex

/-- The fifth regular abscissa on each certified pencil has this ordinate. -/
theorem regularSquareScaled (a b c x : Int) (relation : c=a+b+a*b*x) :
    (a*b)^2*((1+a*x)*(1+b*x)*(1+c*x))=((c-a)*(c-b))^2 := by
  subst c
  grind

theorem residueFive (c : Nat) : (c*c)%8 ≠ 5 := by
  have h := Nat.mod_lt c (show 0<8 by decide)
  rw [Nat.mul_mod]
  have cases : c%8=0 ∨ c%8=1 ∨ c%8=2 ∨ c%8=3 ∨ c%8=4 ∨
      c%8=5 ∨ c%8=6 ∨ c%8=7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

/-- On the (16,3136) pencil a regular input different from the Pell seed is impossible. -/
theorem noRegularScaled (c k s x : Nat) : c*c ≠ 1+4*(2*k+1)^2+16*s*x := by
  intro h
  have e : 1+4*(2*k+1)^2+16*s*x = 5+8*(2*k*k+2*k+2*s*x) := by grind
  rw [e] at h
  have v : (c*c)%8=5 := by omega
  exact residueFive c v

#print axioms regularSquareScaled
#print axioms residueFive
#print axioms noRegularScaled
end W122.FreePellIndex
