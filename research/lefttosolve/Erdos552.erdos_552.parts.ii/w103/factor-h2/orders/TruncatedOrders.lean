import PrimePartial
import PrimeCheck
import ObstructionPrimeGap
import RelativePrimeOrders

/-! Finite primality certificates for the full regularity range and its prime-gap consequences. -/
namespace Ramsey552.TruncatedOrders
open RegularOrders

/-- These are precisely the ordinary positive natural numbers with only trivial divisors. -/
def Prime (p : Nat) : Prop := 2≤p ∧ PrimeCheck.test p

theorem realizes {k n p : Nat} (atLeast : 2≤k) (even : k%2=0) (prime : Prime p)
    (start : (k+1)*p≤n) (stop : n≤p*p) : ExistsAt k n := by
  have positive : 0<p := by have := prime.1;omega
  have large : 2<p := by
    by_cases small : p=2
    · subst p;simp only [Nat.mul_two] at start stop;omega
    · have := prime.1;omega
  have odd : p%2=1 := by
    by_cases h : p%2=0
    · have bad : (2:Nat)=1 ∨ 2=p := prime.2 (⟨2,by omega⟩ : Fin (p+1)) h
      rcases bad with impossible|equal <;> omega
    · omega
  exact PrimePartial.possible atLeast even odd (PrimeCheck.divisor positive prime.2) start stop

theorem prime_free {k n c : Nat} (two : 2≤k) (even : k%2=0)
    (lo : (k+c+1)^2≤n) (hi : n<(k+c+3)^2) (absent : ¬ExistsAt k n) :
    ∀ p, k+c+3≤p → p≤k+2*c+1 → ¬Prime p :=
  ObstructionPrimeGap.missing_forces_gap realizes two even lo hi absent

theorem threshold
    (bertrand : ∀ s : Nat,s≠0 → ∃ p,Prime p ∧ s<p ∧ p≤2*s)
    {k n : Nat} (hk : 2≤k) (even : k%2=0) (room : (2*(k+1))^2≤n) : ExistsAt k n :=
  PartialOrderBounds.all_after bertrand realizes hk even room

theorem asymptotic_degree
    (primes : ∀ d,0<d → ∃ B,∀ s, B≤s → ∃ p, Prime p ∧ s<p ∧ d*p≤(d+1)*s)
    (d : Nat) (positive : 0<d) :
    ∃ B, ∀ n, B≤n.sqrt → ∃ k, k%2=0 ∧ ExistsAt k n ∧ d*n.sqrt≤(d+1)*(k+3) :=
  RelativePrimeOrders.every_large_order realizes primes d positive

/-- These examples use nonempty partial classes on both odd and even orders. -/
example : ExistsAt 4 37 := realizes (p:=7) (by decide) (by decide) ⟨by decide,by decide⟩ (by decide) (by decide)
example : ExistsAt 6 80 := realizes (p:=11) (by decide) (by decide) ⟨by decide,by decide⟩ (by decide) (by decide)

#print axioms realizes
#print axioms prime_free
#print axioms threshold
#print axioms asymptotic_degree
end Ramsey552.TruncatedOrders
