import PrimePrefixCompletion

namespace WilsonCRT
open Finset

/-- The first prime factor beyond a cutoff extends its exact observed prefix
by one element and leaves every intervening prime absent. -/
theorem least_additional_prime {N k lo : ℕ}
    (many : k ≤ N.primeFactors.card)
    (few : (N.primeFactors ∩ primesThrough lo).card < k) :
    ∃ p : ℕ, p.Prime ∧ lo < p ∧ p ∣ N ∧
      N.primeFactors ∩ primesThrough (p-1) =
        N.primeFactors ∩ primesThrough lo ∧
      N.primeFactors ∩ primesThrough p =
        insert p (N.primeFactors ∩ primesThrough lo) ∧
      (N.primeFactors ∩ primesThrough p).card =
        (N.primeFactors ∩ primesThrough lo).card + 1 := by
  classical
  let P := N.primeFactors
  let F := primesThrough lo
  let S := P ∩ F
  let T := P \ F
  have nonempty : T.Nonempty := by
    by_contra empty
    have subset : P ⊆ F := by
      intro q hq
      by_contra outside
      exact empty ⟨q,mem_sdiff.mpr ⟨hq,outside⟩⟩
    have same : S=P := Finset.inter_eq_left.mpr subset
    change S.card < k at few
    rw [same] at few
    omega
  let p := T.min' nonempty
  have member : p ∈ T := Finset.min'_mem T nonempty
  obtain ⟨inP,outside⟩ := mem_sdiff.mp member
  have prime : p.Prime := (Nat.mem_primeFactors.mp inP).1
  have divides : p ∣ N := (Nat.mem_primeFactors.mp inP).2.1
  have above : lo < p := by
    by_contra! small
    exact outside (mem_filter.mpr ⟨mem_range.mpr (by omega),prime⟩)
  have least (q : ℕ) (hq : q ∈ T) : p ≤ q := Finset.min'_le T q hq
  have before : P ∩ primesThrough (p-1)=S := by
    apply Finset.ext
    intro q
    constructor
    · intro hq
      obtain ⟨divisor,cutoff⟩ := mem_inter.mp hq
      have bound := mem_range.mp (mem_filter.mp cutoff).1
      have qprime : q.Prime := (Nat.mem_primeFactors.mp divisor).1
      have within : q ≤ lo := by
        by_contra! later
        have absent : q ∉ F := by
          intro present
          have other := mem_range.mp (mem_filter.mp present).1
          omega
        have first := least q (mem_sdiff.mpr ⟨divisor,absent⟩)
        omega
      exact mem_inter.mpr ⟨divisor,mem_filter.mpr ⟨mem_range.mpr (by omega),qprime⟩⟩
    · intro hq
      obtain ⟨divisor,cutoff⟩ := mem_inter.mp hq
      have bound := mem_range.mp (mem_filter.mp cutoff).1
      have qprime : q.Prime := (Nat.mem_primeFactors.mp divisor).1
      exact mem_inter.mpr ⟨divisor,mem_filter.mpr ⟨mem_range.mpr (by omega),qprime⟩⟩
  have atPrime : P ∩ primesThrough p=insert p S := by
    apply Finset.ext
    intro q
    constructor
    · intro hq
      by_cases equal : q=p
      · exact mem_insert.mpr (Or.inl equal)
      obtain ⟨divisor,cutoff⟩ := mem_inter.mp hq
      have bound := mem_range.mp (mem_filter.mp cutoff).1
      have qprime : q.Prime := (Nat.mem_primeFactors.mp divisor).1
      have old : q ∈ P ∩ primesThrough (p-1) :=
        mem_inter.mpr ⟨divisor,mem_filter.mpr ⟨mem_range.mpr (by omega),qprime⟩⟩
      rw [before] at old
      exact mem_insert_of_mem old
    · intro hq
      rcases mem_insert.mp hq with rfl | old
      · exact mem_inter.mpr ⟨inP,mem_filter.mpr ⟨mem_range.mpr (by omega),prime⟩⟩
      obtain ⟨divisor,cutoff⟩ := mem_inter.mp old
      have bound := mem_range.mp (mem_filter.mp cutoff).1
      have qprime : q.Prime := (Nat.mem_primeFactors.mp divisor).1
      exact mem_inter.mpr ⟨divisor,mem_filter.mpr ⟨mem_range.mpr (by omega),qprime⟩⟩
  have absent : p ∉ S := fun h => outside (mem_inter.mp h).2
  refine ⟨p,prime,above,divides,before,atPrime,?_⟩
  change (P ∩ primesThrough p).card=S.card+1
  rw [atPrime,Finset.card_insert_of_notMem absent]

/-- Each prime divisor of a positive consecutive product is at most the
larger neighbor, which closes finite least-factor refinements. -/
theorem pronic_prime_le_succ {p m U : ℕ} (prime : p.Prime)
    (positive : 0 < m) (bound : m ≤ U) (divides : p ∣ m*(m+1)) :
    p ≤ U+1 := by
  rcases prime.dvd_mul.mp divides with left | right
  · have first := Nat.le_of_dvd positive left
    omega
  · have second := Nat.le_of_dvd (Nat.succ_pos m) right
    omega

#print axioms least_additional_prime
#print axioms pronic_prime_le_succ
end WilsonCRT
