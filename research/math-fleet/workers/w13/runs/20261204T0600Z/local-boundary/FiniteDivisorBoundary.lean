module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Boundary of a finite paired-divisor sieve for Erdos 647

This file proves a limitation of one precise search mechanism.  Fix a finite set
of positive tested divisors and finitely many backward shifts.  There are
arbitrarily large inputs for which the doubled count of tested divisors at every
shift is at most the Erdos 647 budget.  The actual total divisor counts can be
larger.  Thus these results do not establish an Erdos 647 witness or preclude
arguments using further prime factors, unbounded shifts, or global information.
-/

@[expose] public section

namespace Erdos647FiniteBoundary

/-- Positive divisors selected from an arbitrary finite test set. -/
def testedDivisors (D : Finset ℕ) (m : ℕ) : Finset ℕ :=
  D.filter fun d => 0 < d ∧ d ∣ m

/-- Every proper divisor is at most half the positive integer. -/
theorem proper_divisor_le_half {d k : ℕ} (hd : d ∣ k) (hlt : d < k) :
    d ≤ k / 2 := by
  obtain ⟨q, rfl⟩ := hd
  have hq : 2 ≤ q := by
    by_contra h
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hq' with rfl | rfl <;> simp_all
  have hmul := Nat.mul_le_mul_left d hq
  omega

/-- A simple universal bound: twice the number of divisors is at most `k + 2`. -/
theorem twice_card_divisors_le {k : ℕ} (hk : 0 < k) :
    2 * k.divisors.card ≤ k + 2 := by
  have hs : k.properDivisors ⊆ Finset.Icc 1 (k / 2) := by
    intro d hd
    obtain ⟨hdk, hdlt⟩ := Nat.mem_properDivisors.mp hd
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_properDivisors hd, proper_divisor_le_half hdk hdlt⟩
  have hc := Finset.card_le_card hs
  have he : k.divisors.card = k.properDivisors.card + 1 := by
    rw [← Nat.insert_self_properDivisors (Nat.ne_of_gt hk)]
    simp
  simp only [Nat.card_Icc] at hc
  omega

theorem testedDivisors_subset_divisors (D : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    testedDivisors D k ⊆ k.divisors := by
  intro d hd
  exact Nat.mem_divisors.mpr
    ⟨(Finset.mem_filter.mp hd).2.2, Nat.ne_of_gt hk⟩

theorem twice_card_testedDivisors_le (D : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    2 * (testedDivisors D k).card ≤ k + 2 := by
  exact (Nat.mul_le_mul_left 2
    (Finset.card_le_card (testedDivisors_subset_divisors D hk))).trans
      (twice_card_divisors_le hk)

/-- On a multiple of every positive tested divisor, subtraction reproduces
the divisibility pattern of the shift itself. -/
theorem testedDivisors_sub_eq (D : Finset ℕ) {n k : ℕ} (hkn : k ≤ n)
    (hn : ∀ d ∈ D, 0 < d → d ∣ n) :
    testedDivisors D (n - k) = testedDivisors D k := by
  ext d
  simp only [testedDivisors, Finset.mem_filter]
  constructor
  · rintro ⟨hd, hdpos, hsub⟩
    exact ⟨hd, hdpos, (Nat.dvd_sub_iff_right hkn (hn d hd hdpos)).mp hsub⟩
  · rintro ⟨hd, hdpos, hdk⟩
    exact ⟨hd, hdpos, (Nat.dvd_sub_iff_right hkn (hn d hd hdpos)).mpr hdk⟩

/-- A common multiple survives every shift up to itself, not merely a fixed
finite prefix, when only the fixed tested divisors are counted. -/
theorem testedDivisors_all_shifts_of_dvd (D : Finset ℕ) (n : ℕ)
    (hn : ∀ d ∈ D, 0 < d → d ∣ n) :
    ∀ k : ℕ, 0 < k → k ≤ n →
      testedDivisors D (n - k) = testedDivisors D k ∧
        2 * (testedDivisors D (n - k)).card ≤ k + 2 := by
  intro k hk hkn
  have he := testedDivisors_sub_eq D hkn hn
  refine ⟨he, ?_⟩
  rw [he]
  exact twice_card_testedDivisors_le D hk

/-- Any finite divisor test set and finite shift set admit arbitrarily large
inputs that survive every doubled-cardinality test.  This is about the tested
divisors, not the total number of divisors of `n - k`. -/
theorem finite_paired_divisor_sieve_survivors (D : Finset ℕ) (K A : ℕ) :
    ∃ n : ℕ, A < n ∧ K < n ∧
      ∀ k : ℕ, 0 < k → k ≤ K →
        testedDivisors D (n - k) = testedDivisors D k ∧
          2 * (testedDivisors D (n - k)).card ≤ k + 2 := by
  let L := (D.sup id).factorial
  let n := (A + K + 1) * L
  have hL : 1 ≤ L := Nat.factorial_pos _
  have hnlow : A + K + 1 ≤ n := by
    dsimp [n]
    simpa using Nat.mul_le_mul_left (A + K + 1) hL
  have hn : ∀ d ∈ D, 0 < d → d ∣ n := by
    intro d hd hdpos
    have hdmax : d ≤ D.sup id := Finset.le_sup (f := id) hd
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_factorial hdpos hdmax) _
  refine ⟨n, by omega, by omega, ?_⟩
  intro k hk hkK
  have he := testedDivisors_sub_eq D (show k ≤ n by omega) hn
  refine ⟨he, ?_⟩
  rw [he]
  exact twice_card_testedDivisors_le D hk

/-- The survivors in the preceding theorem form an infinite set. -/
theorem finite_paired_divisor_sieve_survivors_infinite (D : Finset ℕ) (K : ℕ) :
    Set.Infinite {n : ℕ | K < n ∧ ∀ k : ℕ, 0 < k → k ≤ K →
      2 * (testedDivisors D (n - k)).card ≤ k + 2} := by
  apply Set.infinite_of_forall_exists_gt
  intro A
  obtain ⟨n, hAn, hKn, hn⟩ := finite_paired_divisor_sieve_survivors D K A
  exact ⟨n, ⟨hKn, fun k hk hkK => (hn k hk hkK).2⟩, hAn⟩

/-- The actual finite certificate that includes complementary divisors. -/
def pairedTestedDivisors (D : Finset ℕ) (m : ℕ) : Finset ℕ :=
  testedDivisors D m ∪ (testedDivisors D m).image (fun d => m / d)

theorem card_pairedTestedDivisors_le (D : Finset ℕ) (m : ℕ) :
    (pairedTestedDivisors D m).card ≤ 2 * (testedDivisors D m).card := by
  have hu := Finset.card_union_le (testedDivisors D m)
    ((testedDivisors D m).image (fun d => m / d))
  have hi := Finset.card_image_le (s := testedDivisors D m) (f := fun d => m / d)
  dsimp [pairedTestedDivisors]
  omega

/-- No paired test can reject a common multiple of the fixed test divisors. -/
theorem paired_sieve_cannot_reject_multiple (D : Finset ℕ) (n : ℕ)
    (hn : ∀ d ∈ D, 0 < d → d ∣ n) :
    ∀ k : ℕ, 0 < k → k ≤ n →
      (pairedTestedDivisors D (n - k)).card ≤ k + 2 := by
  intro k hk hkn
  exact (card_pairedTestedDivisors_le D (n - k)).trans
    ((testedDivisors_all_shifts_of_dvd D n hn k hk hkn).2)

/-- Infinitely many inputs beyond the root problem's threshold survive every
backward-shift test based on a fixed finite divisor set and its paired divisors. -/
theorem all_shift_paired_sieve_survivors_infinite (D : Finset ℕ) :
    Set.Infinite {n : ℕ | 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
      (pairedTestedDivisors D (n - k)).card ≤ k + 2} := by
  apply Set.infinite_of_forall_exists_gt
  intro A
  let L := (D.sup id).factorial
  let n := (A + 25) * L
  have hL : 1 ≤ L := Nat.factorial_pos _
  have hnlow : A + 25 ≤ n := by
    dsimp [n]
    simpa using Nat.mul_le_mul_left (A + 25) hL
  have hn : ∀ d ∈ D, 0 < d → d ∣ n := by
    intro d hd hdpos
    have hdmax : d ≤ D.sup id := Finset.le_sup (f := id) hd
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_factorial hdpos hdmax) _
  refine ⟨n, ⟨by omega, ?_⟩, by omega⟩
  intro k hk hkn
  exact paired_sieve_cannot_reject_multiple D n hn k hk (Nat.le_of_lt hkn)

/-- A fixed paired-divisor sieve covering all inputs from 25 through X must
have every positive common multiple of its test divisors greater than X-24. -/
theorem paired_sieve_cover_requires_large_common_multiple
    (D : Finset ℕ) (L X : ℕ) (hL : 0 < L)
    (hdiv : ∀ d ∈ D, 0 < d → d ∣ L)
    (hcover : ∀ n : ℕ, 24 < n → n ≤ X →
      ∃ k : ℕ, 0 < k ∧ k < n ∧
        k + 2 < (pairedTestedDivisors D (n - k)).card) :
    X - 24 < L := by
  by_contra h
  have hLX : L ≤ X - 24 := by omega
  let n := (24 / L) * L + L
  have hmod : 24 % L < L := Nat.mod_lt 24 hL
  have hdecomp : (24 / L) * L + 24 % L = 24 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod 24 L
  have hn24 : 24 < n := by dsimp [n]; omega
  have hnX : n ≤ X := by dsimp [n]; omega
  have hLn : L ∣ n := Nat.dvd_add (Nat.dvd_mul_left L (24 / L)) (dvd_refl L)
  have hn : ∀ d ∈ D, 0 < d → d ∣ n := by
    intro d hd hdpos
    exact (hdiv d hd hdpos).trans hLn
  obtain ⟨k, hk, hkn, hbad⟩ := hcover n hn24 hnX
  have hgood := paired_sieve_cannot_reject_multiple D n hn k hk (Nat.le_of_lt hkn)
  omega

/-- Quantitative obstruction stated using the least common multiple of the
positive test divisors. Zero, if present in D, is ignored by the test definition. -/
theorem paired_sieve_cover_requires_large_lcm (D : Finset ℕ) (X : ℕ)
    (hcover : ∀ n : ℕ, 24 < n → n ≤ X →
      ∃ k : ℕ, 0 < k ∧ k < n ∧
        k + 2 < (pairedTestedDivisors D (n - k)).card) :
    X - 24 < (D.filter (fun d => 0 < d)).lcm id := by
  apply paired_sieve_cover_requires_large_common_multiple D
    ((D.filter (fun d => 0 < d)).lcm id) X ?_ ?_ hcover
  · apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro d hd
    exact Nat.ne_of_gt (Finset.mem_filter.mp hd).2
  · intro d hd hdpos
    exact Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr ⟨hd, hdpos⟩)

/-- Explicit finite tuples of prime cofactors suffice for a finite prefix.
The primality hypotheses are inputs, not assertions of a prime-tuple conjecture. -/
theorem factorial_prime_tuple_prefix (K t : ℕ) (ht : K + 1 < t)
    (hprime : ∀ k : ℕ, 0 < k → k ≤ K →
      Nat.Prime ((K.factorial / k) * t - 1)) :
    ∀ k : ℕ, 0 < k → k ≤ K →
      ArithmeticFunction.sigma 0 (K.factorial * t - k) ≤ k + 2 := by
  intro k hk hkK
  have hd : k ∣ K.factorial := Nat.dvd_factorial hk hkK
  have ha : 1 ≤ K.factorial / k :=
    Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos K) hd) hk
  have hat : t ≤ (K.factorial / k) * t := by
    simpa using Nat.mul_le_mul_right t ha
  have hkp : k < (K.factorial / k) * t - 1 := by omega
  have hp := hprime k hk hkK
  have hcop : k.Coprime ((K.factorial / k) * t - 1) :=
    (Nat.coprime_of_lt_prime (Nat.ne_of_gt hk) hkp hp).symm
  have he : K.factorial * t - k = k * ((K.factorial / k) * t - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc,
      Nat.mul_div_cancel' hd]
  rw [ArithmeticFunction.sigma_zero_apply, he, hcop.card_divisors_mul,
    hp.divisors]
  rw [Finset.card_pair (Ne.symm hp.ne_one), Nat.mul_comm]
  exact twice_card_divisors_le hk

/-- The exact unproved simultaneous-primality input needed for the conditional
unbounded-prefix result below. It is passed as a hypothesis, never as an axiom. -/
def UnboundedFactorialPrimeTuples (K : ℕ) : Prop :=
  ∀ A : ℕ, ∃ t : ℕ, A < t ∧ ∀ k : ℕ, 0 < k → k ≤ K →
    Nat.Prime ((K.factorial / k) * t - 1)

/-- Conditional actual divisor-count control for every fixed finite prefix.
No full Erdos 647 witness follows from this statement. -/
theorem unbounded_actual_prefixes_of_prime_tuples (K : ℕ)
    (h : UnboundedFactorialPrimeTuples K) (A : ℕ) :
    ∃ n : ℕ, A < n ∧ K < n ∧
      ∀ k : ℕ, 0 < k → k ≤ K →
        ArithmeticFunction.sigma 0 (n - k) ≤ k + 2 := by
  obtain ⟨t, ht, hp⟩ := h (max A (K + 1))
  have hfac : 1 ≤ K.factorial := Nat.factorial_pos K
  have hnlow : t ≤ K.factorial * t := by
    simpa using Nat.mul_le_mul_right t hfac
  have htK : K + 1 < t := (le_max_right A (K + 1)).trans_lt ht
  have htA : A < t := (le_max_left A (K + 1)).trans_lt ht
  exact ⟨K.factorial * t, lt_of_lt_of_le htA hnlow,
    by omega, factorial_prime_tuple_prefix K t htK hp⟩

/-- An elementary countermodel to exchanging the finite-prefix quantifiers.
The relation here is `k + 1 < n`, not the divisor-count relation. -/
theorem finite_prefix_quantifier_countermodel :
    (∀ K : ℕ, ∃ n : ℕ, 24 < n ∧ K < n ∧
      ∀ k : ℕ, 0 < k → k ≤ K → k + 1 < n) ∧
    ¬ (∃ n : ℕ, 24 < n ∧ ∀ k : ℕ, 0 < k → k < n → k + 1 < n) := by
  constructor
  · intro K
    refine ⟨K + 26, by omega, by omega, ?_⟩
    intro k hk hkK
    omega
  · rintro ⟨n, hn, h⟩
    have := h (n - 1) (by omega) (by omega)
    omega

#print axioms finite_paired_divisor_sieve_survivors
#print axioms finite_paired_divisor_sieve_survivors_infinite
#print axioms all_shift_paired_sieve_survivors_infinite
#print axioms paired_sieve_cover_requires_large_lcm
#print axioms factorial_prime_tuple_prefix
#print axioms unbounded_actual_prefixes_of_prime_tuples
#print axioms finite_prefix_quantifier_countermodel

end Erdos647FiniteBoundary
