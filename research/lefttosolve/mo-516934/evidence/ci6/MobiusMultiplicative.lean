import MobiusEndpoint

open scoped BigOperators

namespace MO516934

/-- The direct sum of one copy of the integers for each prime. Positive
rationals have exactly these signed prime-exponent coordinates. -/
abbrev PrimeExponentGroup := Nat.Primes →₀ ℤ

noncomputable def exponentMoment (a : ℝ) (v : PrimeExponentGroup) : ℝ :=
  v.prod (fun _ k => valuationMoment a 0 k)

private theorem moment_symm' (a : ℝ) (r s : ℤ) :
    valuationMoment a r s = valuationMoment a s r := by
  unfold valuationMoment
  split_ifs <;> first | omega | rfl

private theorem moment_difference (a : ℝ) (r s : ℤ) :
    valuationMoment a 0 (s - r) = valuationMoment a r s := by
  unfold valuationMoment
  split_ifs <;> first | omega | rfl

private theorem matrix_form {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dotProduct (star x) (K.mulVec x) = ∑ i, ∑ j, x i * K i j * x j := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- The finite product of prime valuation correlations is PSD on the
whole signed exponent group, with an arbitrary number of nonzero primes. -/
theorem exponentMoment_psd (a : ℝ) (ha : 0 ≤ a) (hh : a ≤ 1 / 2) :
    OnFiniteListsPSD (fun r s : PrimeExponentGroup => exponentMoment a (s - r)) := by
  classical
  intro n t x
  let S := Finset.univ.biUnion (fun i : Fin n => (t i).support)
  have sub (i j : Fin n) : (t j - t i).support ⊆ S := by
    intro p hp
    by_contra hn
    have zero (l : Fin n) : t l p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hm
      exact hn (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hm⟩)
    have hv := Finsupp.mem_support_iff.mp hp
    simp [Finsupp.sub_apply, zero] at hv
  let M (p : Nat.Primes) : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => valuationMoment a (t i p) (t j p)
  have each (p : Nat.Primes) : (M p).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      change star (valuationMoment a (t j p) (t i p)) = valuationMoment a (t i p) (t j p)
      simpa using moment_symm' a (t j p) (t i p)
    · intro w
      rw [matrix_form]
      exact valuationMoment_psd a ha hh n (fun i => t i p) w
  let P (F : Finset Nat.Primes) : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => ∏ p ∈ F, M p i j
  have product_psd (F : Finset Nat.Primes) : (P F).PosSemidef := by
    induction F using Finset.induction_on with
    | empty =>
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      · ext i j
        change star (∏ p ∈ (∅ : Finset Nat.Primes), M p j i) =
          ∏ p ∈ (∅ : Finset Nat.Primes), M p i j
        simp
      · intro w
        rw [matrix_form]
        simp only [P, Finset.prod_empty, mul_one]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        exact mul_self_nonneg _
    | @insert p F hp ih =>
      have hm : P (insert p F) = (M p).hadamard (P F) := by
        ext i j
        change (∏ q ∈ insert p F, M q i j) = M p i j * ∏ q ∈ F, M q i j
        exact Finset.prod_insert hp
      rw [hm]
      exact (each p).hadamard ih
  have repr (i j : Fin n) : exponentMoment a (t j - t i) = P S i j := by
    unfold exponentMoment Finsupp.prod
    calc
      _ = ∏ p ∈ S, valuationMoment a 0 ((t j - t i) p) := by
        apply Finset.prod_subset (sub i j)
        intro p _ hp
        simp [Finsupp.notMem_support_iff.mp hp, valuationMoment]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p _
        exact moment_difference a (t i p) (t j p)
  simp_rw [repr]
  rw [← matrix_form (P S) x]
  exact (product_psd S).dotProduct_mulVec_nonneg x

private noncomputable def integerFactors (n : ℕ) : ℕ →₀ ℤ :=
  n.factorization.mapRange (fun k : ℕ => (k : ℤ)) (by simp)

noncomputable def primeExponents (n : ℕ) : PrimeExponentGroup :=
  (integerFactors n).subtypeDomain Nat.Prime

private theorem integerFactors_support (n : ℕ) : (integerFactors n).support = n.primeFactors := by
  rw [integerFactors, Finsupp.support_mapRange_of_injective, Nat.support_factorization]
  exact Int.ofNat_injective

private theorem moment_natural_product (a : ℝ) (n : ℕ) :
    exponentMoment a (primeExponents n) =
      ∏ p ∈ n.primeFactors, valuationMoment a 0 (n.factorization p : ℤ) := by
  have hp : ∀ p ∈ (integerFactors n).support, Nat.Prime p := by
    intro p h
    exact Nat.prime_of_mem_primeFactors (integerFactors_support n ▸ h)
  change ((integerFactors n).subtypeDomain Nat.Prime).prod
      (fun (_ : Subtype Nat.Prime) (k : ℤ) => valuationMoment a 0 k) = _
  rw [Finsupp.prod_subtypeDomain_index (h := fun (_ : ℕ) (k : ℤ) => valuationMoment a 0 k) hp]
  change (∏ p ∈ (integerFactors n).support, valuationMoment a 0 (n.factorization p : ℤ)) = _
  rw [integerFactors_support]

/-- On positive integers this is the literal arithmetic-function datum
μ(n)·a^ω(n), where ω counts distinct prime factors. -/
theorem exponentMoment_restrict (a : ℝ) (n : ℕ) (hn : n ≠ 0) :
    exponentMoment a (primeExponents n) =
      (ArithmeticFunction.moebius n : ℝ) * a ^ ArithmeticFunction.cardDistinctFactors n := by
  classical
  rw [moment_natural_product]
  by_cases hs : Squarefree n
  · have hprod : (∏ p ∈ n.primeFactors, valuationMoment a 0 (n.factorization p : ℤ)) =
        (-a) ^ n.primeFactors.card := by
      calc
        _ = ∏ _p ∈ n.primeFactors, (-a) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hf := Nat.factorization_eq_one_of_squarefree hs
            (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
          simp [hf, valuationMoment]
        _ = _ := Finset.prod_const _
    have hcard : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
      rw [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]
    rw [hprod, ArithmeticFunction.moebius_apply_of_squarefree hs,
      ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hs,
      hcard]
    push_cast
    rw [← mul_pow]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp only [Int.cast_zero, zero_mul]
    have hex : ∃ p, 1 < n.factorization p := by
      by_contra! h
      exact hs (Nat.squarefree_of_factorization_le_one hn h)
    obtain ⟨p, hpf⟩ := hex
    have hp : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    apply Finset.prod_eq_zero hp
    unfold valuationMoment
    split_ifs <;> first | omega | rfl

private theorem exponentMoment_even (a : ℝ) (v : PrimeExponentGroup) :
    exponentMoment a (-v) = exponentMoment a v := by
  classical
  unfold exponentMoment Finsupp.prod
  simp only [Finsupp.support_neg, Finsupp.neg_apply]
  apply Finset.prod_congr rfl
  intro p _
  unfold valuationMoment
  split_ifs <;> first | omega | rfl

/-- A real positive-definite group extension, including evenness and the
literal values on the integer cone. The group is in prime-exponent coordinates. -/
def HasRealMobiusExtension (a : ℝ) : Prop :=
  ∃ φ : PrimeExponentGroup → ℝ, (∀ v, φ (-v) = φ v) ∧
    OnFiniteListsPSD (fun r s : PrimeExponentGroup => φ (s - r)) ∧
    ∀ n : ℕ, n ≠ 0 →
      φ (primeExponents n) =
        (ArithmeticFunction.moebius n : ℝ) * a ^ ArithmeticFunction.cardDistinctFactors n

private def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

private theorem primeExponents_two_pow (m : ℕ) :
    primeExponents (2 ^ m) = Finsupp.single primeTwo (m : ℤ) := by
  classical
  ext p
  change ((2 ^ m).factorization (p : ℕ) : ℤ) = Finsupp.single primeTwo (m : ℤ) p
  rw [Nat.prime_two.factorization_pow]
  by_cases he : primeTwo = p
  · subst p
    change ((Finsupp.single 2 m 2 : ℕ) : ℤ) = Finsupp.single primeTwo (m : ℤ) primeTwo
    simp
  · have hc : 2 ≠ (p : ℕ) := fun h => he (Subtype.ext h)
    simp [Finsupp.single_apply, he, hc, Ne.symm he, Ne.symm hc]

/-- For the original range 0 ≤ a, an arbitrary real positive-definite
extension of the Möbius data on the prime-exponent group exists exactly
up to and including a = 1/2. -/
theorem hasRealMobiusExtension_iff (a : ℝ) (ha : 0 ≤ a) :
    HasRealMobiusExtension a ↔ a ≤ 1 / 2 := by
  constructor
  · rintro ⟨φ, hev, hp, hmatch⟩
    have posAxis (m : ℕ) : φ (Finsupp.single primeTwo (m : ℤ)) =
        valuationMoment a 0 (m : ℤ) := by
      rw [← primeExponents_two_pow, hmatch (2 ^ m) (pow_ne_zero _ (by decide))]
      cases m with
      | zero =>
        simp [valuationMoment]
      | succ k =>
        rw [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (Nat.succ_ne_zero k),
          ArithmeticFunction.cardDistinctFactors_apply_prime_pow Nat.prime_two (Nat.succ_ne_zero k)]
        unfold valuationMoment
        split_ifs <;> first | omega | norm_num
    have axis (z : ℤ) : φ (Finsupp.single primeTwo z) = valuationMoment a 0 z := by
      cases z with
      | ofNat n => exact posAxis n
      | negSucc n =>
        have hz : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
        rw [hz, Finsupp.single_neg, hev, posAxis]
        unfold valuationMoment
        split_ifs <;> first | omega | rfl
    have pd (r s : ℤ) :
        φ (Finsupp.single primeTwo s - Finsupp.single primeTwo r) = valuationMoment a r s := by
      rw [← Finsupp.single_sub, axis, moment_difference]
    apply (valuationMoment_psd_iff a ha).mp
    intro n t x
    have htest := hp n (fun i => Finsupp.single primeTwo (t i)) x
    simpa only [pd] using htest
  · intro hh
    exact ⟨exponentMoment a, exponentMoment_even a, exponentMoment_psd a ha hh,
      exponentMoment_restrict a⟩

end MO516934
