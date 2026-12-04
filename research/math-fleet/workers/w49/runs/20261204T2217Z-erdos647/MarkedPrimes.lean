import FormalConjectures.ErdosProblems.«647»

/-! The finite arithmetic implication used in the growing-window sieve for Erdős 647. -/

open scoped BigOperators
open ArithmeticFunction.sigma

namespace W49.MarkedPrimes

/-- Each nonzero prime exponent contributes a factor of at least two to the divisor count. -/
theorem two_pow_omega_le_sigma {m : ℕ} (hm : 0 < m) :
    2 ^ m.primeFactors.card ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm.ne']
  calc
    (2 : ℕ) ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have nonzero : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      omega

/-- The cardinal of any marked-prime set is at most the sum of the numbers of
prime factors of its possible predecessors. Overlap between shifts is allowed. -/
theorem card_le_sum_omega (n : ℕ) (K M : Finset ℕ)
    (positive : ∀ k ∈ K, k < n)
    (witness : ∀ p ∈ M, Nat.Prime p ∧ ∃ k ∈ K, p ∣ n-k) :
    M.card ≤ ∑ k ∈ K, (n-k).primeFactors.card := by
  have cover : M ⊆ K.biUnion (fun k => (n-k).primeFactors) := by
    intro p hp
    obtain ⟨prime, k, hk, divides⟩ := witness p hp
    refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
    have pos : 0 < n-k := Nat.sub_pos_of_lt (positive k hk)
    exact prime.mem_primeFactors divides pos.ne'
  exact (Finset.card_le_card cover).trans Finset.card_biUnion_le

/-- Every marked prime is supplied a predecessor. Its multiplicative contribution
to the total budget is then accounted for, even if several primes use one shift. -/
theorem pow_card_le_product (n : ℕ) (K M : Finset ℕ)
    (positive : ∀ k ∈ K, k < n)
    (witness : ∀ p ∈ M, Nat.Prime p ∧ ∃ k ∈ K, p ∣ n-k)
    (budget : ∀ k ∈ K, σ 0 (n-k) ≤ k+2) :
    (2 : ℕ) ^ M.card ≤ ∏ k ∈ K, (k+2) := by
  calc
    (2 : ℕ) ^ M.card ≤ 2 ^ (∑ k ∈ K, (n-k).primeFactors.card) :=
      Nat.pow_le_pow_right (by decide) (card_le_sum_omega n K M positive witness)
    _ = ∏ k ∈ K, (2 : ℕ) ^ (n-k).primeFactors.card :=
      (Finset.prod_pow_eq_pow_sum K (fun k => (n-k).primeFactors.card) 2).symm
    _ ≤ ∏ k ∈ K, (k+2) := Finset.prod_le_prod' (fun k hk =>
      (two_pow_omega_le_sigma (Nat.sub_pos_of_lt (positive k hk))).trans (budget k hk))

/-- Exactly those primes of the testing set whose residue class marks some shift. -/
noncomputable def markedPrimes (n : ℕ) (K P : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => p.Prime ∧ ∃ k ∈ K, n ≡ k [MOD p])

/-- The residue-defined marked set used by the sieve obeys the product budget. -/
theorem marked_prime_budget (n : ℕ) (K P : Finset ℕ)
    (positive : ∀ k ∈ K, k < n)
    (budget : ∀ k ∈ K, σ 0 (n-k) ≤ k+2) :
    (2 : ℕ) ^ (markedPrimes n K P).card ≤ ∏ k ∈ K, (k+2) := by
  classical
  apply pow_card_le_product n K _ positive ?_ budget
  intro p hp
  have member : p ∈ P ∧ p.Prime ∧ ∃ k ∈ K, n ≡ k [MOD p] :=
    by simpa only [markedPrimes, Finset.mem_filter] using hp
  obtain ⟨_, prime, k, hk, same⟩ := member
  exact ⟨prime, k, hk, same.symm.dvd'⟩

#print axioms W49.MarkedPrimes.two_pow_omega_le_sigma
#print axioms W49.MarkedPrimes.card_le_sum_omega
#print axioms W49.MarkedPrimes.pow_card_le_product
#print axioms W49.MarkedPrimes.marked_prime_budget

/-- A consecutive block of J offsets contains at least floor(J/p) multiples of p
among its predecessors. The first chosen offset is 1 + ((n−1) mod p). -/
theorem div_le_card_block_hits {n J p : ℕ} (hn : J < n) (hp : 0 < p) :
    J / p ≤ ((Finset.Icc 1 J).filter (fun k => p ∣ n-k)).card := by
  let f (i : ℕ) := 1 + (n-1) % p + i*p
  apply Finset.le_card_of_inj_on_range f
  · intro i hi
    have hb := Nat.mul_le_mul_right p (show i+1 ≤ J/p from hi)
    rw [Nat.add_mul, Nat.one_mul] at hb
    have htop := Nat.div_mul_le_self J p
    have hres := Nat.mod_lt (n-1) hp
    have hmod : f i ≡ n [MOD p] := by
      dsimp [f]
      apply Nat.add_mul_modulus_modEq_iff.mpr
      calc
        1 + (n-1)%p ≡ 1 + (n-1) [MOD p] := Nat.ModEq.add_left 1 (Nat.mod_modEq _ _)
        _ = n := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmod.dvd'⟩ <;>
      dsimp [f] <;> omega
  · intro i _ j _ heq
    exact Nat.mul_right_cancel hp (Nat.add_left_cancel heq)

/-- Small-prime divisibility incidences may be counted shift-by-shift, in
addition to all marked primes taken from a disjoint testing pool. -/
theorem marked_and_small_incidence_bound (n : ℕ) (K P S : Finset ℕ)
    (positive : ∀ k ∈ K, k < n) (primes : ∀ p ∈ S, Nat.Prime p)
    (sep : Disjoint P S) :
    (markedPrimes n K P).card + (∑ p ∈ S, (K.filter (fun k => p ∣ n-k)).card) ≤
      ∑ k ∈ K, (n-k).primeFactors.card := by
  classical
  have cover : markedPrimes n K P ⊆ K.biUnion (fun k => (n-k).primeFactors \ S) := by
    intro p hp
    obtain ⟨hin, prime, k, hk, same⟩ : p ∈ P ∧ p.Prime ∧ ∃ k ∈ K, n ≡ k [MOD p] :=
      by simpa only [markedPrimes, Finset.mem_filter] using hp
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_sdiff.mpr
      ⟨prime.mem_primeFactors same.symm.dvd' (Nat.sub_pos_of_lt (positive k hk)).ne',
        Finset.disjoint_left.mp sep hin⟩⟩
  have large : (markedPrimes n K P).card ≤ ∑ k ∈ K, ((n-k).primeFactors \ S).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have count : (∑ p ∈ S, (K.filter (fun k => p ∣ n-k)).card) =
      ∑ k ∈ K, ((n-k).primeFactors ∩ S).card := by
    calc
      _ = ∑ p ∈ S, ∑ k ∈ K, if p ∣ n-k then 1 else 0 := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ k ∈ K, ∑ p ∈ S, if p ∣ n-k then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        have same : S.filter (fun p => p ∣ n-k) = (n-k).primeFactors ∩ S := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨hs, hd⟩ => ⟨(primes p hs).mem_primeFactors hd
            (Nat.sub_pos_of_lt (positive k hk)).ne', hs⟩,
            fun ⟨hf, hs⟩ => ⟨hs, Nat.dvd_of_mem_primeFactors hf⟩⟩
        rw [← same, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [count]
  calc
    _ ≤ (∑ k ∈ K, ((n-k).primeFactors \ S).card) +
        (∑ k ∈ K, ((n-k).primeFactors ∩ S).card) := Nat.add_le_add_right large _
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => Finset.card_sdiff_add_card_inter _ _)

/-- The deterministic small-prime floor contributions and marked large primes
fit together under the actual multiplicative divisor budget. -/
theorem marked_and_floor_budget (n J : ℕ) (P S : Finset ℕ) (hn : J < n)
    (primes : ∀ p ∈ S, Nat.Prime p) (sep : Disjoint P S)
    (budget : ∀ k ∈ Finset.Icc 1 J, σ 0 (n-k) ≤ k+2) :
    (2 : ℕ) ^ ((markedPrimes n (Finset.Icc 1 J) P).card + ∑ p ∈ S, J / p) ≤
      ∏ k ∈ Finset.Icc 1 J, (k+2) := by
  have positive : ∀ k ∈ Finset.Icc 1 J, k < n := fun _ hk =>
    lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hn
  have floors : (∑ p ∈ S, J / p) ≤
      ∑ p ∈ S, ((Finset.Icc 1 J).filter (fun k => p ∣ n-k)).card :=
    Finset.sum_le_sum (fun p hp => div_le_card_block_hits hn (primes p hp).pos)
  have bound := (Nat.add_le_add_left floors (markedPrimes n (Finset.Icc 1 J) P).card).trans
    (marked_and_small_incidence_bound n (Finset.Icc 1 J) P S positive primes sep)
  calc
    _ ≤ 2 ^ (∑ k ∈ Finset.Icc 1 J, (n-k).primeFactors.card) :=
      Nat.pow_le_pow_right (by decide) bound
    _ = ∏ k ∈ Finset.Icc 1 J, (2 : ℕ) ^ (n-k).primeFactors.card :=
      (Finset.prod_pow_eq_pow_sum _ (fun k => (n-k).primeFactors.card) 2).symm
    _ ≤ _ := Finset.prod_le_prod' (fun k hk =>
      (two_pow_omega_le_sigma (Nat.sub_pos_of_lt (positive k hk))).trans (budget k hk))

#print axioms W49.MarkedPrimes.div_le_card_block_hits
#print axioms W49.MarkedPrimes.marked_and_small_incidence_bound
#print axioms W49.MarkedPrimes.marked_and_floor_budget

end W49.MarkedPrimes
