import FormalConjectures.ErdosProblems.«854»
import GapPrimeDivisors

namespace W388GapPersistence

private theorem canonical_gap_iff {m d : Nat} :
    d ∈ Erdos854.gapSet m ↔ ∃ a b, IsGap m a b ∧ d=b-a := by
  have sorted : (Erdos235.coprimeList m).Pairwise (· < ·) :=
    Finset.sortedLT_sort _
  have entries : ∀ n, n ∈ Erdos235.coprimeList m ↔ n<m ∧ m.Coprime n := by
    intro n
    simp [Erdos235.coprimeList]
  change d ∈ (W388GapAdjacency.differences (Erdos235.coprimeList m)).toFinset ↔ _
  rw [List.mem_toFinset]
  exact gap_iff _ sorted entries

/-- The finite catalogue uses ordinary consecutive pairs in the sorted interval
    below the modulus. All such gap values persist when an unused odd prime
    is appended. The three-copy witness does not require cyclic closure. -/
theorem gapSet_mul_prime {m q : Nat} (prime : q.Prime) (odd : 3 ≤ q)
    (fresh : ¬ q ∣ m) : Erdos854.gapSet m ⊆ Erdos854.gapSet (m*q) := by
  intro d hd
  obtain ⟨a,b,old,eq⟩ := canonical_gap_iff.mp hd
  obtain ⟨i,_,newGap⟩ := lift_of_prime_divisors old odd prime.eq_one_or_self_of_dvd fresh
  exact canonical_gap_iff.mpr ⟨a+i*m,b+i*m,newGap,by omega⟩

#print axioms canonical_gap_iff
#print axioms gapSet_mul_prime

end W388GapPersistence
