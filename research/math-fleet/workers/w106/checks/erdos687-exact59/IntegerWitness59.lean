prelude
import Init.Data.List.Nat.Range
import Init.Data.Nat.Div.Lemmas
import Init.Omega

namespace Fleet687.Exact59
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def listed : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]

private def witnessResidue : Nat → Nat
  | 2 => 1
  | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 => 2
  | 29 => 18
  | 31 => 4
  | 37 => 34
  | 41 => 6
  | 43 => 10
  | 47 => 17
  | 53 => 7
  | 59 => 25
  | _ => 0

theorem witness_covers_all_117 : ∃ a : Nat → Nat, ∀ m : Nat, 1 ≤ m → m ≤ 117 →
    ∃ p ∈ listed, m % p = a p % p := by
  have table : ∀ m ∈ List.range 118, 1 ≤ m →
      ∃ p ∈ listed, m % p = witnessResidue p % p := by decide +kernel
  refine ⟨witnessResidue, ?_⟩
  intro m lower upper
  exact table m (List.mem_range.mpr (by omega)) lower

/-- Primality characterized by positivity and the absence of nontrivial proper divisors. -/
def primeByDivisors (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

theorem listed_iff_small_prime (p : Nat) :
    p ∈ listed ↔ p ≤ 59 ∧ primeByDivisors p := by
  have bound : ∀ q ∈ listed, q < 60 := by decide +kernel
  have test : ∀ q ∈ List.range 60, q ∈ listed ↔
      2 ≤ q ∧ ∀ d ∈ List.range q, 2 ≤ d → q % d ≠ 0 := by decide +kernel
  constructor
  · intro hp
    have hlt := bound p hp
    obtain ⟨two, noFactor⟩ := (test p (List.mem_range.mpr hlt)).mp hp
    exact ⟨by omega, two, fun d hd hdp => noFactor d (List.mem_range.mpr hdp) hd⟩
  · rintro ⟨hp, two, noFactor⟩
    exact (test p (List.mem_range.mpr (by omega))).mpr
      ⟨two, fun d hd htwo => noFactor d htwo (List.mem_range.mp hd)⟩

theorem lower_117_by_prime_divisors : ∃ a : Nat → Nat, ∀ m : Nat, 1 ≤ m → m ≤ 117 →
    ∃ p : Nat, p ≤ 59 ∧ primeByDivisors p ∧ m % p = a p % p := by
  obtain ⟨a, covers⟩ := witness_covers_all_117
  refine ⟨a, ?_⟩
  intro m hm hupper
  obtain ⟨p, hp, hit⟩ := covers m hm hupper
  obtain ⟨small, prime⟩ := (listed_iff_small_prime p).mp hp
  exact ⟨p, small, prime, hit⟩

end Fleet687.Exact59

#print axioms Fleet687.Exact59.witness_covers_all_117
#print axioms Fleet687.Exact59.listed_iff_small_prime
#print axioms Fleet687.Exact59.lower_117_by_prime_divisors
