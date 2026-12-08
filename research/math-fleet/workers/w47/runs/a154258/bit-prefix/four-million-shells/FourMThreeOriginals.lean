import FourMFactorCheck
import MultiplicityKernel

set_option maxRecDepth 4004100
set_option maxHeartbeats 0

namespace A154258.Bits.Cert4004000.Basis
open A154258.Bits.Multiplicity

theorem three_mask :
    (((marks P (rows.map Prod.fst)).three ||| (2^12-1)) &&& (2^(4004000+1)-1)) =
      2^(4004000+1)-1 := by decide +kernel

theorem three_original_primes {n : Nat} (lo : 12 ≤ n) (hi : n ≤ 4004000) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ PrimeWitness n p ∧
      PrimeWitness n q ∧ PrimeWitness n r := by
  exact three_of_certificate (P:=P) (B:=4004000) (qs:=2001) (lo:=12) (rows:=rows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors (by decide +kernel) (by decide +kernel) three_mask lo hi

/-- After deleting any two rival residuals, a genuine prime still gives the exact
registered Fibonacci equation throughout the interval. -/
theorem original_after_two_deletions {n : Nat} (lo : 12 ≤ n) (hi : n ≤ 4004000)
    (x y : Nat) : ∃ p, p ≠ x ∧ p ≠ y ∧ PrimeWitness n p := by
  obtain ⟨p,q,r,pq,pr,qr,hp,hq,hr⟩ := three_original_primes lo hi
  by_cases px : p = x <;> by_cases py : p = y <;>
    by_cases qx : q = x <;> by_cases qy : q = y
    <;> first | exact ⟨p,by omega,by omega,hp⟩ | exact ⟨q,by omega,by omega,hq⟩ |
                exact ⟨r,by omega,by omega,hr⟩

#print axioms three_original_primes
#print axioms original_after_two_deletions
end A154258.Bits.Cert4004000.Basis
