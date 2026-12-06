import FourClassification
import LargestWitnessRuns

set_option autoImplicit false
namespace A154258.Five

/-- A fixed odd prime is a genuine representation prime for each target in the four-run. -/
def SharedFourPrime (p n : ℕ) : Prop := ∀ i, i<4 → PrimeWitness p (n+i)

theorem shared_four_prime_iff (p n : ℕ) (hn : Odd n) :
    SharedFourPrime p n ↔ p.Prime ∧ Odd p ∧ (n=p+2 ∨ n=p+4) := by
  constructor
  · intro all
    obtain ⟨hp,odd,d,_,first⟩ := all 0 (by decide)
    have le : p≤n := by omega
    have even : Even (n-p) := by
      obtain ⟨u,hu⟩ := hn
      obtain ⟨v,hv⟩ := odd
      exact ⟨u-v,by omega⟩
    have elig (i : ℕ) (hi : i<4) : Eligible (n-p+i) := by
      obtain ⟨_,_,a,ha,e⟩ := all i hi
      rw [show n-p+i=a by omega]
      exact ha
    have alternatives := (even_four_iff (n-p) even).mp elig
    exact ⟨hp,odd,by omega⟩
  · rintro ⟨hp,ho,h⟩ i hi
    exact ⟨hp,ho,n-p+i,eligible_small (by omega) (by omega),by omega⟩

/-- At odd base n, there are two distinct common representing primes precisely for twins n−4,n−2. -/
theorem two_shared_four_iff_twin_primes (n : ℕ) (hn : Odd n) :
    (∃ p q : ℕ, p≠q ∧ SharedFourPrime p n ∧ SharedFourPrime q n) ↔
      (n-4).Prime ∧ (n-2).Prime := by
  constructor
  · rintro ⟨p,q,neq,hp,hq⟩
    obtain ⟨pp,_,ap⟩ := (shared_four_prime_iff p n hn).mp hp
    obtain ⟨pq,_,aq⟩ := (shared_four_prime_iff q n hn).mp hq
    have cases : (n-4=p ∧ n-2=q) ∨ (n-4=q ∧ n-2=p) := by omega
    rcases cases with ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [a,b] using And.intro pp pq
    · simpa only [a,b] using And.intro pq pp
  · rintro ⟨hp,hq⟩
    have lower := hp.two_le
    obtain ⟨k,hk⟩ := hn
    have hn' : Odd n := ⟨k,hk⟩
    refine ⟨n-4,n-2,by omega,(shared_four_prime_iff _ n hn').mpr ?_,
      (shared_four_prime_iff _ n hn').mpr ?_⟩
    · exact ⟨hp,⟨(n-4)/2,by omega⟩,Or.inr (by omega)⟩
    · exact ⟨hq,⟨(n-2)/2,by omega⟩,Or.inl (by omega)⟩

#print axioms shared_four_prime_iff
#print axioms two_shared_four_iff_twin_primes
end A154258.Five
