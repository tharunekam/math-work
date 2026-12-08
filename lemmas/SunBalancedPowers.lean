prelude
import lemmas.SunMultiplicativeCrossing
import lemmas.SunPowerApproximation

namespace SunMultiplicative

/-- Arbitrarily late integer exponents make 2·3^b/5^k arbitrarily close to 1
in both directions. Taking L to infinity gives the multiplicative approximation
required for sharp primitive offset slack. -/
theorem balanced_powers (L B : Nat) (h : 0<L) :
    ∃ b k, B<b ∧ B<k ∧ L*(2*3^b)<(L+1)*5^k ∧ L*5^k<(L+1)*(2*3^b) := by
  obtain ⟨u,v,hu,hv,hlo,hhi⟩ := near_unity L B h
  obtain ⟨b,k,hb,hk,hbnd,hknd⟩ := target_two (by omega : 0<u) h hlo hhi
  exact ⟨b,k,Nat.lt_of_lt_of_le hu hb,Nat.lt_of_lt_of_le hv hk,hbnd,hknd⟩

#print axioms balanced_powers
end SunMultiplicative
