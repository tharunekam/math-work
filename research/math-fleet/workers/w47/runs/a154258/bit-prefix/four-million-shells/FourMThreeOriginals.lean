module

public import FourMThreePremises
public import MultiplicityKernel
public import FourMMaskLemma

set_option maxRecDepth 8000
set_option maxHeartbeats 0

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis
open A154258.Bits.Multiplicity

attribute [local irreducible] P rows marks PrimeWitness

theorem three_original_primes {n : Nat} (lo : 12 ≤ n) (hi : n ≤ 4004000) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ PrimeWitness n p ∧
      PrimeWitness n q ∧ PrimeWitness n r :=
  @three_of_marked_bit P 4004000 2001 n rows
    WindowPremises.no_zero WindowPremises.no_one WindowPremises.no_two WindowPremises.cut
    checked_factors WindowPremises.eligible WindowPremises.distinct (WindowCert.all_bits n lo hi) hi

/-- After deleting any two rival residuals, a genuine prime still gives the exact
registered Fibonacci equation throughout the interval. -/
theorem original_after_two_deletions {n : Nat} (lo : 12 ≤ n) (hi : n ≤ 4004000)
    (x y : Nat) : ∃ p, p ≠ x ∧ p ≠ y ∧ PrimeWitness n p := by
  obtain ⟨p,q,r,pq,pr,qr,hp,hq,hr⟩ := three_original_primes lo hi
  rcases ne_or_eq p x with px | rfl
  · rcases ne_or_eq p y with py | rfl
    · exact ⟨p,px,py,hp⟩
    · rcases ne_or_eq q x with qx | rfl
      · exact ⟨q,qx,pq.symm,hq⟩
      · exact ⟨r,qr.symm,pr.symm,hr⟩
  · rcases ne_or_eq q y with qy | rfl
    · exact ⟨q,pq.symm,qy,hq⟩
    · exact ⟨r,pr.symm,qr.symm,hr⟩

#print axioms three_original_primes
#print axioms original_after_two_deletions
end A154258.Bits.Cert4004000.Basis
