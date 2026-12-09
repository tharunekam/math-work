import ExecutableClassSound
import PrunedPrefixLists

namespace WilsonPrefixKernel
open WilsonCRT

/-- The omitted primes recorded by an exact prefix cannot divide the number. -/
theorem omitted_prime_does_not_divide {N lo p : ℕ} (positive : N≠0)
    (selected : List ℕ)
    (prefix : N.primeFactors∩primesThrough lo=selected.toFinset)
    (prime : p.Prime) (small : p≤lo) (omitted : p∉selected) : ¬p∣N := by
  intro divides
  have present : p∈N.primeFactors∩primesThrough lo := by
    refine Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,divides,positive⟩,?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime⟩
  rw [prefix] at present
  exact omitted (List.mem_toFinset.mp present)

/-- The prefix guard allows the finite checker to discard roots belonging
to another exact prefix before running the residual factor-count test. -/
theorem reject_exact_prefix_class (L R omitted ps : List ℕ) (S : Finset ℕ) (c : ℕ → ℕ)
    (cover : S ⊆ L.toFinset ∪ R.toFinset) (prime : ∀ p ∈ S,p.Prime)
    (diag : ∀ p ∈ S,p ∣ c p+1) (off : ∀ p ∈ S,∀ q ∈ S,q≠p → p ∣ c q)
    {D k lo hi m : ℕ} (value : D=∏p∈S,p) (pos : 0<m) (small : m<D)
    (root : ∀ p∈S,p∣m*(m+1)) (lower : lo≤m) (upper : m≤hi)
    (absent : ∀p∈omitted,¬p∣m*(m+1))
    (allPrime : ∀ p∈ps,p.Prime) (sorted : ps.Pairwise (·<·))
    (domain : Covered ps (m*(m+1)))
    (checked : checkExactPrefix k lo hi D (L.map c) (R.map c) omitted ps=true) :
    (m*(m+1)).primeFactors.card<k := by
  have passed := checkWith_true (rejectExactPrefix omitted ps k) L R S c
    cover prime diag off value small root lower upper checked
  simp only [rejectExactPrefix,Bool.or_eq_true_iff] at passed
  rcases passed with excluded | rejected
  · obtain ⟨p,hp,divides⟩ := List.any_eq_true.mp excluded
    exact False.elim (absent p hp (of_decide_eq_true divides))
  · exact rejectRemaining_sound ps (by positivity) allPrime sorted domain rejected

#print axioms omitted_prime_does_not_divide
#print axioms reject_exact_prefix_class
end WilsonPrefixKernel
