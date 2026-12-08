import UnitaryOutsidePrime53

/-! Count every prime factor of the odd part of the 53 component in addition
to one outside successor for each divisor of the odd exponent multiplier. -/
namespace UnitaryOutsidePrime53Refined

open OutsidePrimeBalance OutsidePrimeBinary OutsidePrimeSelection

/-- If the unique repeated odd prime is 53, then every prime dividing the odd
half of its unitary component contributes to the lower bound. -/
theorem component_prime_bound {n k t : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (binary : padicValNat 2 n % 4 = 2) (hk : 2 ≤ k)
    (level : n.factorization 53 = 2^k*t) (oddT : Odd t) :
    ((53^(n.factorization 53)+1)/2).primeFactors.card + t.divisors.card + 4 ≤
      (n.primeFactors.erase 2).card := by
  classical
  let R : ℕ := ((53^(2^k))^t+1)/2
  have hn := unit.2.ne'
  have balance : Balance n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  have am : n.factorization 2 % 4 = 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have facts := OutsidePrimePrimary.facts hn balance unique am hk level
  obtain ⟨x,square⟩ := facts.square_plus_one
  obtain ⟨Q,inj,carriers⟩ := OutsideSectorSelection.choose_carriers_complete
    (Nat.two_pow_pos k) oddT (Nat.odd_iff.mpr facts.odd_mod) facts.squarefree
  obtain ⟨m3,m5⟩ := small_primes hn balance unique am
  have m53 := repeat_mem hn unique
  obtain ⟨b,bm,bd,b2,b3,b5,b53,bout⟩ := extra_binary_prime hn balance unique am
  let B := component n 2
  let E : Finset ℕ := {3,5,53,b}
  have supply : Supply n R B (· ∈ n.primeFactors) (component n) := by
    refine ⟨pair_dvd balance,fun {s} ps s2 s53 sq => s53 ((unique s).mp ⟨ps,s2,sq⟩),
      binary_mem hn am,m5,m53,facts.dvd_component,dvd_rfl,five_in_binary am,?_⟩
    rw [ordinary_eq hn unique m5 (by decide) (by decide)]
    decide
  have subsetR : R.primeFactors ⊆ n.primeFactors.erase 2 := by
    intro p mem
    have dvd : p ∣ R := Nat.dvd_of_mem_primeFactors mem
    have oddR : R%2=1 := facts.odd_mod
    have ne : p ≠ 2 := by rintro rfl; omega
    exact Finset.mem_erase.mpr ⟨ne, Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors mem,dvd.trans facts.dvd_n,hn⟩⟩
  have hc (i) : Carrier (· ∈ n.primeFactors) (component n) (Q i) := by
    obtain ⟨hp,dr,np⟩ := carriers i
    have mem := subsetR (Nat.mem_primeFactors.mpr ⟨hp,dr,facts.positive.ne'⟩)
    obtain ⟨q2, qn⟩ := Finset.mem_erase.mp mem
    have q53 : Q i ≠ 53 := fun he => facts.not_fiftythree (he ▸ dr)
    apply carrier_of_prime hp facts.odd_mod dr square facts.not_five facts.not_fiftythree qn _ np
    rw [ordinary_eq hn unique qn q2 q53]
  obtain ⟨S,si,sp⟩ := choose_injective supply Q inj hc
  let T := Finset.univ.image S
  have memT {p : ℕ} (mem : p ∈ T) : ∃ i, S i = p := by simpa [T] using mem
  have subsetT : T ⊆ n.primeFactors.erase 2 := by
    intro p mem
    obtain ⟨i,rfl⟩ := memT mem
    have ne : S i ≠ 2 := by
      intro he
      exact (by decide : ¬Odd 2) (he ▸ (sp i).odd)
    exact Finset.mem_erase.mpr ⟨ne, Nat.mem_primeFactors.mpr ⟨(sp i).prime,(sp i).inN,hn⟩⟩
  have subsetE : E ⊆ n.primeFactors.erase 2 := by
    intro p hp
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Finset.mem_erase.mpr ⟨by decide,m3⟩
    · exact Finset.mem_erase.mpr ⟨by decide,m5⟩
    · exact Finset.mem_erase.mpr ⟨by decide,m53⟩
    · exact Finset.mem_erase.mpr ⟨b2,bm⟩
  have rt : Disjoint R.primeFactors T := Finset.disjoint_left.mpr (by
    intro p pr pt
    obtain ⟨i,rfl⟩ := memT pt
    exact (sp i).notR (Nat.dvd_of_mem_primeFactors pr))
  have exceptions : Disjoint (R.primeFactors ∪ T) E := Finset.disjoint_left.mpr (by
    intro p mp ep
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at ep
    rcases Finset.mem_union.mp mp with mr | mt
    · have dv : p ∣ R := Nat.dvd_of_mem_primeFactors mr
      rcases ep with rfl|rfl|rfl|rfl
      · exact facts.not_three dv
      · exact facts.not_five dv
      · exact facts.not_fiftythree dv
      · exact bout (dv.trans facts.dvd_component)
    · obtain ⟨i,rfl⟩ := memT mt
      rcases ep with he|he|he|he
      · exact (sp i).neThree he
      · exact (sp i).neFive he
      · exact (sp i).neRepeated he
      · exact (sp i).notB (he ▸ bd))
  have full := Finset.union_subset (Finset.union_subset subsetR subsetT) subsetE
  have count := Finset.card_le_card full
  rw [Finset.card_union_of_disjoint exceptions,Finset.card_union_of_disjoint rt] at count
  have tc : T.card = t.divisors.card := by
    simpa [T] using Finset.card_image_of_injective Finset.univ si
  have ec : E.card = 4 := by simp [E,Ne.symm b3,Ne.symm b5,Ne.symm b53]
  rw [tc,ec] at count
  simpa only [R,level,pow_mul] using count

#print axioms component_prime_bound
end UnitaryOutsidePrime53Refined
