import BranchMultiplierInverse
import BranchSeedPrimes

namespace BranchPrimePath

open BranchPathGain BranchMultiplierInterval BranchMultiplierInverse

/-- Vertices are listed from the initial supplier to its final ancestor. -/
def vertices (p : Nat) : List Step → List Nat
  | [] => [p]
  | s :: rest => p :: vertices (next s p) rest

private def fromMultipliers (p : Nat) : List Nat → List Nat
  | [] => [p]
  | m :: rest => p :: fromMultipliers (m * p - 1) rest

private theorem vertices_from_word (path : List Step) (p : Nat) :
    vertices p path = fromMultipliers p (word path).reverse := by
  have forward : vertices p path = fromMultipliers p (path.map factor) := by
    induction path generalizing p with
    | nil => rfl
    | cons s ss ih =>
      change p :: vertices (next s p) ss =
        p :: fromMultipliers (next s p) (ss.map factor)
      rw [ih]
  simpa [word] using forward

/-- Among paths with the observed endpoints, primality of the first
ancestor alone determines every vertex. -/
theorem unique_from_first_prime (s : Step) (ss : List Step)
    (hE : endpoint 183593 (s :: ss) = 146198757377) (hp : (next s 183593).Prime) :
    vertices 183593 (s :: ss) = [183593, 7343719, 308436197, 146198757377] := by
  have h := seed_word_of_irreducible_first s ss hE (fun _ hd => (Nat.dvd_prime hp).mp hd)
  rw [vertices_from_word, h] <;> decide

/-- There is exactly one list of prime vertices for *all* branching paths
from the indicated supplier to the known level-18 seed. -/
theorem existsUnique_prime_vertices :
    ∃! vs : List Nat, (∀ v ∈ vs, Nat.Prime v) ∧
      ∃ path : List Step, vertices 183593 path = vs ∧ endpoint 183593 path = 146198757377 := by
  refine ⟨[183593, 7343719, 308436197, 146198757377], ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact BranchSeedPrimes.prime_183593
    · exact BranchSeedPrimes.prime_7343719
    · exact BranchSeedPrimes.prime_308436197
    · exact BranchSeedPrimes.prime_146198757377
  · exact ⟨[⟨2,4⟩, ⟨0,20⟩, ⟨0,236⟩], by decide⟩
  · rintro vs ⟨allPrime, path, rfl, hE⟩
    cases path with
    | nil => exact ((by decide : ¬ endpoint 183593 [] = 146198757377) hE).elim
    | cons s ss =>
      apply unique_from_first_prime s ss hE
      apply allPrime
      cases ss <;> simp [vertices]

end BranchPrimePath
