prelude
import Repeated41TailEulerOvershoot

namespace Support26407DirectX
open Repeated41TailEulerOvershoot

/-- The ten fixed ordinary primes and the four required primes of the 166783 arm. -/
def base : List Nat := fixed ++ [26407, 131071, 166783, 524287]

private theorem exclude_pair {u v p q : Nat} {V : List Nat}
    (hu : 0 < u) (hv : 0 < v) (pos : ∀ t ∈ V, 0 < t) (present : base ⊆ V)
    (balance : (u+1)*(v+1)*numerator V = 2*u*v*V.prod)
    (distinct : (p :: q :: base).Nodup)
    (over : 2*(p :: q :: base).prod < numerator (p :: q :: base)) :
    ¬ (p ∈ V ∧ q ∈ V) := by
  rintro ⟨hp, hq⟩
  apply excess hu hv V (p :: q :: base) pos distinct _ over balance
  intro t ht
  rcases List.mem_cons.mp ht with h | h
  · subst t
    exact hp
  · rcases List.mem_cons.mp h with eq | mem
    · subst t
      exact hq
    · exact present mem

/-- No two of 671743, 1048447 and 1048573 can occur together on this arm. -/
theorem pairwise_exclusions {u v : Nat} {V : List Nat}
    (hu : 0 < u) (hv : 0 < v) (pos : ∀ t ∈ V, 0 < t) (present : base ⊆ V)
    (balance : (u+1)*(v+1)*numerator V = 2*u*v*V.prod) :
    ¬ (671743 ∈ V ∧ 1048447 ∈ V) ∧
    ¬ (671743 ∈ V ∧ 1048573 ∈ V) ∧
    ¬ (1048447 ∈ V ∧ 1048573 ∈ V) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals exact exclude_pair hu hv pos present balance (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prime_1048447 : Repeated41TailRows.PrimeDivisors 1048447 :=
  Repeated41TailRows.trialPrime_sound (by decide +kernel)

/-- Every occurrence of 2096893 requires 1048447 as an ordinary successor divisor. -/
theorem successor_2096893 {V : List Nat}
    (child : ∀ p ∈ V, ∀ q, Repeated41TailRows.PrimeDivisors q →
      q ≠ 2 → q ≠ 41 → q ∣ p+1 → q ∈ V)
    (hp : 2096893 ∈ V) : 1048447 ∈ V :=
  child 2096893 hp 1048447 prime_1048447 (by decide) (by decide) (by decide +kernel)

/-- Complete direct Euler and successor constraints on the five published X bits. -/
theorem direct_constraints {u v : Nat} {V : List Nat}
    (hu : 0 < u) (hv : 0 < v) (pos : ∀ t ∈ V, 0 < t) (present : base ⊆ V)
    (balance : (u+1)*(v+1)*numerator V = 2*u*v*V.prod)
    (child : ∀ p ∈ V, ∀ q, Repeated41TailRows.PrimeDivisors q →
      q ≠ 2 → q ≠ 41 → q ∣ p+1 → q ∈ V) :
    (¬ (671743 ∈ V ∧ 1048447 ∈ V) ∧
     ¬ (671743 ∈ V ∧ 1048573 ∈ V) ∧
     ¬ (1048447 ∈ V ∧ 1048573 ∈ V)) ∧
    (2096893 ∈ V → 1048447 ∈ V) :=
  ⟨pairwise_exclusions hu hv pos present balance, successor_2096893 child⟩

#print axioms pairwise_exclusions
#print axioms successor_2096893
#print axioms direct_constraints
end Support26407DirectX
