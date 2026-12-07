module
prelude
public import FiniteSunMenu
public import PrimeSquareGap

@[expose] public section
namespace SunA154258.BoundedSquareClause
open FiniteUpper

/-- The registered square exception requires a surviving odd residual distinct
from the square together with a certificate excluding proper divisors below the root. -/
def Registered (m : Nat) : Prop :=
  ∀ n i j : Nat, 450<n → PrimeSquareGap.Prime m → n<(m+1)^2 → 1<i → 1<j →
    (value i%2=1 ∨ value j%2=1) → m^2+value i+(value j)^2=n →
    ∃ r s t, r≠m^2 ∧ 3≤r ∧ r%2=1 ∧ 1<s ∧ 1<t ∧
      (value s%2=1 ∨ value t%2=1) ∧ r+value s+(value t)^2=n ∧
      ∀ d : Nat, 1<d → d<r → d∣r → m≤d

theorem of_below (m : Nat)
    (rows : ∀ i j, 1<i → 1<j → (value i%2=1 ∨ value j%2=1) →
      value i+(value j)^2≤2*m →
      FiniteMenu.Below value PrimeSquareGap.Prime m (value i+(value j)^2)) :
    Registered m := by
  intro n i j _ _ cap hi hj par sum
  have next : (m+1)^2=m^2+2*m+1 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  rw [next] at cap
  obtain ⟨p,s,t,prime,odd,hs,ht,eligible,eq,small⟩ := rows i j hi hj par (by omega)
  have low := prime.1
  refine ⟨p,s,t,by omega,by omega,odd,hs,ht,eligible,by omega,?_⟩
  intro d dlo dhi dvd
  rcases prime.2 d dvd with one | self <;> omega

#print axioms of_below
end SunA154258.BoundedSquareClause
