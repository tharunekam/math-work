import NatFibProgressions
import DuplicateScanAll

namespace A154258.MinimumPeriod.MixedParity

open A154258.SquareProgression A154258.DuplicateProfiles A154258.CollisionProgressions

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def modulus : Nat := 23329213966905
def residue : Nat := 2519391598452
private def factors : List Nat := [3, 5, 7, 11, 23, 31, 41, 47, 61, 241]

private theorem cycle : residues modulus 960 = residues modulus 0 := by decide +kernel

private theorem orbit : scan modulus residue factors 960 (window modulus 0) = true := by decide +kernel

private theorem finite_shifts (d : Nat) (h : d=9 ∨ d=14 ∨ d=17 ∨ d=22 ∨ d=30 ∨ d=59) :
    badShift modulus residue d factors = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- A single odd modulus gives unique indices for each appearing odd prime, across both parities. -/
theorem unique_prime_indices {n p s t b u : Nat} (hp : p.Prime) (ho : Odd p)
    (prog : n % modulus = residue)
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hb : 2 ≤ b) (hu : 2 ≤ u)
    (ad : Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1)
    (bd : Nat.fib b % 2 = 1 ∨ Nat.fib u % 2 = 1)
    (one : p + Nat.fib s + Nat.fib t ^ 2 = n)
    (two : p + Nat.fib b + Nat.fib u ^ 2 = n) : s = b ∧ t = u := by
  have ls := scan_all (by decide : 0 < 960) (by decide) cycle orbit
  have hp2 : 2 < p := by
    obtain ⟨j,hj⟩ := ho
    have h := hp.two_le
    omega
  have hprime (q : Nat) (gt : 1 < q) (hd : q ∣ p) : q = p := by
    rcases (Nat.prime_def.mp hp).2 q hd with h | h
    · omega
    · exact h
  apply unique_on_progression finite_shifts ls (by decide) prog hp2 hprime hs ht hb hu
  · simpa only [CollisionClassification.admissible, NatFibCollision.fib_eq] using ad
  · simpa only [CollisionClassification.admissible, NatFibCollision.fib_eq] using bd
  · simpa only [NatFibProgressions.value_standard, Nat.add_assoc] using one
  · simpa only [NatFibProgressions.value_standard, Nat.add_assoc] using two

theorem mixed_parities (k : Nat) :
    (residue + (2*k)*modulus) % 2 = 0 ∧ (residue + (2*k+1)*modulus) % 2 = 1 := by
  simp [residue, modulus, Nat.add_mod, Nat.mul_mod]

#print axioms unique_prime_indices
#print axioms mixed_parities
end A154258.MinimumPeriod.MixedParity
