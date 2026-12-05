import Init

/-! Arithmetic of parity-rounded heights on the congruence double cover.
The two case alternatives in `fork` are the numerical outputs of the exact
original last-two-letter rewrite. Sheet indices are natural representatives
of a class modulo two so the operation needs no choice of a representative. -/

namespace CayleyGrowth.ParityRoundedTail

def height (a i : Nat) : Nat := a + (a+i)%2

theorem values (a : Nat) :
    (height a 0 = a ∧ height a 1 = a+1) ∨
    (height a 0 = a+1 ∧ height a 1 = a) := by
  unfold height
  omega

theorem mono {a b i : Nat} (h : a ≤ b) : height a i ≤ height b i := by
  unfold height
  omega

theorem shift (a i : Nat) : height (a+1) (i+1) = height a i + 1 := by
  unfold height
  omega

theorem periodic (a i : Nat) : height a (i+2) = height a i := by
  unfold height
  omega

theorem neighbor {a b i : Nat} (h : a ≤ b+1) (k : b ≤ a+1) :
    height a i + 1 = height b (i+1) ∨ height b (i+1) + 1 = height a i := by
  unfold height
  omega

theorem predecessor {a b i : Nat} (h : a = b+1) :
    height a i = height b (i+1)+1 := by
  unfold height
  omega

theorem fork {p x y r s i : Nat}
    (rewrite : x+1 ≤ p ∨ y+1 ≤ p ∨ r ≤ p ∨ s ≤ p)
    (cx : height x (i+1) = height p i + 1)
    (cy : height y (i+1) = height p i + 1)
    (rx : height x (i+1) ≤ height r i+1)
    (sy : height y (i+1) ≤ height s i+1) :
    height r i = height p i ∨ height s i = height p i := by
  rcases rewrite with hx|hy|hr|hs
  · unfold height at *
    omega
  · unfold height at *
    omega
  · have hw := mono (i:=i) hr
    omega
  · have hw := mono (i:=i) hs
    omega

theorem opens_pair (a d : Nat) :
    (if height a 0 = d then 1 else 0) + (if height a 1 = d then 1 else 0) =
    (if a = d then 1 else 0) + (if a+1 = d then 1 else 0) := by
  rcases values a with h|h
  · simp only [h.1,h.2]
  · simp only [h.1,h.2,Nat.add_comm]

theorem two_step {a b c : Nat} (h : a+b < b+c) : a<c := by omega

end CayleyGrowth.ParityRoundedTail

#print axioms CayleyGrowth.ParityRoundedTail.values
#print axioms CayleyGrowth.ParityRoundedTail.mono
#print axioms CayleyGrowth.ParityRoundedTail.shift
#print axioms CayleyGrowth.ParityRoundedTail.periodic
#print axioms CayleyGrowth.ParityRoundedTail.neighbor
#print axioms CayleyGrowth.ParityRoundedTail.predecessor
#print axioms CayleyGrowth.ParityRoundedTail.fork
#print axioms CayleyGrowth.ParityRoundedTail.opens_pair
#print axioms CayleyGrowth.ParityRoundedTail.two_step
