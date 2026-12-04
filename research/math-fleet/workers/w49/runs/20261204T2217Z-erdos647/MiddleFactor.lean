import FiniteDivisorBarrier

/-! At a multiple of `D!`, a failed divisor budget requires divisors whose two
complementary factors both exceed `D`. Counting the remaining divisors also
gives a lower bound for the number of such factors. -/

namespace W49.MiddleFactor

/-- The divisors of `m` for which both members of the factor pair exceed `D`. -/
def middleDivisors (D m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun a => D < a ∧ D < m/a)

private theorem cover_count (D m : ℕ) (hm : 0 < m) :
    m.divisors.card ≤ 2 * (m.divisors.filter (· ≤ D)).card + (middleDivisors D m).card := by
  let small := m.divisors.filter (· ≤ D)
  let image := small.image (fun x => m/x)
  let mid := middleDivisors D m
  have cover : m.divisors ⊆ (small ∪ image) ∪ mid := by
    intro a ha
    have dvd := Nat.dvd_of_mem_divisors ha
    by_cases low : a ≤ D
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, low⟩))
    by_cases coLow : m/a ≤ D
    · have mult := Nat.div_mul_cancel dvd
      have coMemDiv : m/a ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd, hm.ne'⟩
      have coPos := Nat.pos_of_mem_divisors coMemDiv
      have back : m/(m/a) = a := by
        have h := Nat.mul_div_cancel_left a coPos
        rwa [mult] at h
      have coMem : m/a ∈ small := Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd, hm.ne'⟩, coLow⟩
      have him : a ∈ image := Finset.mem_image.mpr ⟨m/a, coMem, back⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ him)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ha, Nat.lt_of_not_ge low, Nat.lt_of_not_ge coLow⟩)
  have all := Finset.card_le_card cover
  have split := Finset.card_union_le (small ∪ image) mid
  have edge := Finset.card_union_le small image
  have image_le : image.card ≤ small.card := Finset.card_image_le
  change m.divisors.card ≤ 2*small.card+mid.card
  omega

/-- If every positive number up to `D` divides `n`, every small divisor of
the predecessor divides `k`. Only the middle divisors lie outside the resulting
upper bound and its complementary copy. -/
theorem count_at_common_multiple {D n k : ℕ}
    (multiple : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ n) (hk : 0 < k) (hkn : k < n) :
    (n-k).divisors.card ≤ 2*k.divisors.card + (middleDivisors D (n-k)).card := by
  have small : (n-k).divisors.filter (· ≤ D) ⊆ k.divisors := by
    intro a ha
    obtain ⟨mem, bound⟩ := Finset.mem_filter.mp ha
    have divides := multiple a (Nat.pos_of_mem_divisors mem) bound
    have shift := Nat.dvd_sub divides (Nat.dvd_of_mem_divisors mem)
    have eq : n-(n-k) = k := by omega
    rw [eq] at shift
    exact Nat.mem_divisors.mpr ⟨shift, hk.ne'⟩
  have small_count := Finset.card_le_card small
  have split := cover_count D (n-k) (by omega)
  omega

/-- The counting estimate applies in particular to every multiple of `D!`. -/
theorem count_at_factorial_multiple {D n k : ℕ} (hn : D.factorial ∣ n)
    (hk : 0 < k) (hkn : k < n) :
    (n-k).divisors.card ≤ 2*k.divisors.card + (middleDivisors D (n-k)).card :=
  count_at_common_multiple (fun _ pos bound => (Nat.dvd_factorial pos bound).trans hn) hk hkn

private theorem witness_of_middle_nonempty {D m : ℕ} (pos : 0 < (middleDivisors D m).card) :
    ∃ a : ℕ, a ∣ m ∧ D < a ∧ D < m/a := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp pos
  obtain ⟨mem, large, coLarge⟩ := Finset.mem_filter.mp ha
  exact ⟨a, Nat.dvd_of_mem_divisors mem, large, coLarge⟩

/-- A failure at any common multiple of the positive numbers through `D`
requires a divisor with both factors above the cutoff. -/
theorem middle_divisor_of_failure_of_all_small_dvd {D n k : ℕ}
    (multiple : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ n) (hk : 0 < k) (hkn : k < n)
    (failure : k+2 < (n-k).divisors.card) :
    ∃ a : ℕ, a ∣ n-k ∧ D < a ∧ D < (n-k)/a := by
  have count := count_at_common_multiple multiple hk hkn
  have budget := W49.FiniteDivisorBarrier.twice_card_divisors_le_budget k
  apply witness_of_middle_nonempty
  omega

/-- The failed predecessor at a common multiple has an explicit product
representation with two factors above `D`. -/
theorem factorization_of_failure_of_all_small_dvd {D n k : ℕ}
    (multiple : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ n) (hk : 0 < k) (hkn : k < n)
    (failure : k+2 < (n-k).divisors.card) :
    ∃ a b : ℕ, D < a ∧ D < b ∧ n-k = a*b := by
  obtain ⟨a, dvd, ha, hb⟩ := middle_divisor_of_failure_of_all_small_dvd multiple hk hkn failure
  exact ⟨(n-k)/a, a, hb, ha, (Nat.div_mul_cancel dvd).symm⟩

/-- A strict failure forces at least `k+3-2τ(k)` middle divisors. -/
theorem middle_count_of_failure {D n k : ℕ} (hn : D.factorial ∣ n)
    (hk : 0 < k) (hkn : k < n) (failure : k+2 < (n-k).divisors.card) :
    k+3-2*k.divisors.card ≤ (middleDivisors D (n-k)).card := by
  have upper := count_at_factorial_multiple hn hk hkn
  omega

/-- At every failing positive shift, one divisor and its complementary divisor
are both strictly larger than `D`. -/
theorem middle_divisor_of_failure {D n k : ℕ} (hn : D.factorial ∣ n)
    (hk : 0 < k) (hkn : k < n) (failure : k+2 < (n-k).divisors.card) :
    ∃ a : ℕ, a ∣ n-k ∧ D < a ∧ D < (n-k)/a := by
  have split := cover_count D (n-k) (by omega)
  have fits := W49.FiniteDivisorBarrier.combined_small_divisors_fit hn hk hkn.le
  apply witness_of_middle_nonempty
  omega

/-- The same failed predecessor admits a product decomposition into two
factors strictly larger than `D`. -/
theorem factorization_of_failure {D n k : ℕ} (hn : D.factorial ∣ n)
    (hk : 0 < k) (hkn : k < n) (failure : k+2 < (n-k).divisors.card) :
    ∃ a b : ℕ, D < a ∧ D < b ∧ n-k = a*b := by
  obtain ⟨a, dvd, ha, hb⟩ := middle_divisor_of_failure hn hk hkn failure
  exact ⟨(n-k)/a, a, hb, ha, (Nat.div_mul_cancel dvd).symm⟩

#print axioms W49.MiddleFactor.count_at_common_multiple
#print axioms W49.MiddleFactor.middle_divisor_of_failure_of_all_small_dvd
#print axioms W49.MiddleFactor.factorization_of_failure_of_all_small_dvd
#print axioms W49.MiddleFactor.count_at_factorial_multiple
#print axioms W49.MiddleFactor.middle_count_of_failure
#print axioms W49.MiddleFactor.middle_divisor_of_failure
#print axioms W49.MiddleFactor.factorization_of_failure

end W49.MiddleFactor
