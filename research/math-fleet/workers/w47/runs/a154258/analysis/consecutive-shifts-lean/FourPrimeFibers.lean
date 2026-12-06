import FourTwinPrimes

set_option autoImplicit false
namespace A154258.Five

/-- Complete prime-fiber description with no restriction on the parity of the base. -/
theorem shared_four_prime_all_bases (p n : ℕ) :
    SharedFourPrime p n ↔ p.Prime ∧ Odd p ∧
      (n=p+2 ∨ n=p+3 ∨ n=p+4 ∨
        ∃ t, 4≤t ∧ ¬3∣t ∧ n=p+Nat.fib t^2) := by
  constructor
  · intro all
    obtain ⟨hp,odd,d,_,first⟩ := all 0 (by decide)
    have le : p≤n := by omega
    have elig (i : ℕ) (hi : i<4) : Eligible (n-p+i) := by
      obtain ⟨_,_,a,ha,e⟩ := all i hi
      rw [show n-p+i=a by omega]
      exact ha
    refine ⟨hp,odd,?_⟩
    rcases (four_eligible_iff (n-p)).mp elig with h | h | h | ⟨t,ht,hn,e⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨t,ht,hn,by omega⟩))
  · rintro ⟨hp,odd,h⟩ i hi
    have le : p≤n := by rcases h with e | e | e | ⟨t,_,_,e⟩ <;> omega
    have d : n-p=2 ∨ n-p=3 ∨ n-p=4 ∨ ∃ t, 4≤t ∧ ¬3∣t ∧ n-p=Nat.fib t^2 := by
      rcases h with e | e | e | ⟨t,ht,hn,e⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr ⟨t,ht,hn,by omega⟩))
    exact ⟨hp,odd,n-p+i,(four_eligible_iff (n-p)).mpr d i hi,by omega⟩

theorem shared_five_prime_iff (p n : ℕ) :
    (∀ i, i<5 → PrimeWitness p (n+i)) ↔ p.Prime ∧ Odd p ∧ (n=p+2 ∨ n=p+3) := by
  constructor
  · intro all
    obtain ⟨hp,odd,d,_,first⟩ := all 0 (by decide)
    have le : p≤n := by omega
    have elig (i : ℕ) (hi : i<5) : Eligible (n-p+i) := by
      obtain ⟨_,_,a,ha,e⟩ := all i hi
      rw [show n-p+i=a by omega]
      exact ha
    have d := (five_starts_iff (n-p)).mp elig
    exact ⟨hp,odd,by omega⟩
  · rintro ⟨hp,odd,h⟩ i hi
    exact ⟨hp,odd,n-p+i,eligible_small (by omega) (by omega),by omega⟩

theorem five_common_prime_unique (n p q : ℕ)
    (a : ∀ i, i<5 → PrimeWitness p (n+i)) (b : ∀ i, i<5 → PrimeWitness q (n+i)) : p=q := by
  obtain ⟨_,⟨u,hu⟩,ap⟩ := (shared_five_prime_iff p n).mp a
  obtain ⟨_,⟨v,hv⟩,aq⟩ := (shared_five_prime_iff q n).mp b
  omega

#print axioms shared_four_prime_all_bases
#print axioms shared_five_prime_iff
#print axioms five_common_prime_unique
end A154258.Five
