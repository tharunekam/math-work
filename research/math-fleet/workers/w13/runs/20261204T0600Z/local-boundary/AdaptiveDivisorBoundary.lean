module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Log

/-!
# A boundary for logarithmically capped adaptive divisor-pair sieves

The finite test library may depend on both the endpoint and the shift. If
every tested divisor is at most `Nat.log 16 n`, infinitely many endpoints
above 24 pass every paired-divisor lower-bound test. The construction uses
an explicitly constructed common multiple bounded by `16 ^ b` and the exact
common-multiple boundary. It says nothing about the full divisor count or larger test caps.
-/

@[expose] public section

namespace Erdos647AdaptiveBoundary

/- The following elementary core is copied without changes from the checked
FiniteDivisorBoundary.lean (SHA256
4b02201ba16696fd4f0e59c18c607a0684c754e49215a12d26fadb64c1016f87).
Only the namespace is different. This standalone copy avoids requiring a
serialized local module for the new proof. -/
namespace Core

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

end Core

open Core

/-- A recursively constructed common multiple: one primorial at each
successive halving of the index. -/
def primorialWheel (b : ℕ) : ℕ :=
  if _hb : b = 0 then 1 else primorial b * primorialWheel (b / 2)
termination_by b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hb) (by decide)

theorem primorialWheel_pos (b : ℕ) : 0 < primorialWheel b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rw [primorialWheel]
    split_ifs with hb
    · omega
    · exact Nat.mul_pos (primorial_pos b)
        (ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)))

/-- Every positive integer through `b` divides the constructed endpoint.
Remove one prime factor; the residual quotient is at most `b / 2`. -/
theorem dvd_primorialWheel (b : ℕ) :
    ∀ d : ℕ, 0 < d → d ≤ b → d ∣ primorialWheel b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro d hd hdb
    have hb : 0 < b := hd.trans_le hdb
    by_cases hd1 : d = 1
    · simp [hd1]
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    have hpd : d.minFac ≤ d := Nat.minFac_le hd
    have hq : d / d.minFac ≤ b / 2 :=
      (Nat.div_le_div_left hp.two_le (by decide)).trans (Nat.div_le_div_right hdb)
    have hqdiv := ih (b / 2) (Nat.div_lt_self hb (by decide))
      (d / d.minFac) (Nat.div_pos hpd hp.pos) hq
    have hpdiv : d.minFac ∣ primorial b :=
      hp.dvd_primorial_iff.mpr (hpd.trans hdb)
    rw [primorialWheel, dif_neg (Nat.ne_of_gt hb)]
    simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd d)] using
      Nat.mul_dvd_mul hpdiv hqdiv

/-- The positive index itself divides the endpoint, so endpoints grow
without requiring a strict monotonicity statement. -/
theorem le_primorialWheel {b : ℕ} (hb : 0 < b) : b ≤ primorialWheel b :=
  Nat.le_of_dvd (primorialWheel_pos b) (dvd_primorialWheel b b hb le_rfl)

/-- The primorial bound `primorial b ≤ 4^b` gives a fully elementary
exponential bound for the recursively constructed common multiple. -/
theorem primorialWheel_le_16_pow (b : ℕ) : primorialWheel b ≤ 16 ^ b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b = 0
    · subst b
      simp [primorialWheel]
    have hhalf := ih (b / 2)
      (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide))
    have hexp : 2 * (b / 2) ≤ b := Nat.mul_div_le b 2
    calc
      primorialWheel b = primorial b * primorialWheel (b / 2) := by
        rw [primorialWheel, dif_neg hb]
      _ ≤ 4 ^ b * 16 ^ (b / 2) :=
        Nat.mul_le_mul (primorial_le_four_pow b) hhalf
      _ = 4 ^ (b + 2 * (b / 2)) := by
        rw [show (16 : ℕ) = 4 ^ 2 by decide, ← pow_mul, ← pow_add]
      _ ≤ 4 ^ (2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 16 ^ b := by rw [pow_mul]; norm_num

/-- The logarithm is bounded above by the common-multiple index; this is
the direction needed to make every permitted test divisor divide it. -/
theorem log_primorialWheel_le (b : ℕ) : Nat.log 16 (primorialWheel b) ≤ b := by
  have h := Nat.log_mono_right (b := 16) (primorialWheel_le_16_pow b)
  simpa only [Nat.log_pow (by decide : 1 < 16)] using h

/-- At a constructed endpoint, every finite test library below the endpoint
logarithm passes the paired-divisor budget at every positive valid shift. -/
theorem paired_sieve_passes_primorialWheel (b k : ℕ) (D : Finset ℕ)
    (hcap : ∀ d ∈ D, d ≤ Nat.log 16 (primorialWheel b))
    (hk : 0 < k) (hkn : k ≤ primorialWheel b) :
    (pairedTestedDivisors D (primorialWheel b - k)).card ≤ k + 2 := by
  apply paired_sieve_cannot_reject_multiple D (primorialWheel b) ?_ k hk hkn
  intro d hd hdpos
  exact dvd_primorialWheel b d hdpos ((hcap d hd).trans (log_primorialWheel_le b))

/-- An eventual logarithmic cap is enough. Libraries may depend arbitrarily
on both endpoint and shift, with no restrictions at endpoints up to `N`. -/
theorem eventual_logarithmic_adaptive_paired_sieve_survivors
    (N : ℕ) (D : ℕ → ℕ → Finset ℕ)
    (hcap : ∀ n : ℕ, N < n → ∀ k d : ℕ, d ∈ D n k → d ≤ Nat.log 16 n) :
    {n : ℕ | N < n ∧ 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
      (pairedTestedDivisors (D n k) (n - k)).card ≤ k + 2}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro A
  let b := A + N + 25
  let n := primorialWheel b
  have hb : 0 < b := by dsimp [b]; omega
  have hbn : b ≤ n := le_primorialWheel hb
  have hnN : N < n := by dsimp [b] at hbn; omega
  refine ⟨n, ⟨hnN, by dsimp [b] at hbn; omega, ?_⟩,
    by dsimp [b] at hbn; omega⟩
  intro k hk hkn
  exact paired_sieve_passes_primorialWheel b k (D n k)
    (hcap n hnN k) hk hkn.le

/-- In particular, a paired-divisor sieve capped at `floor(log_16 n)` has
infinitely many endpoints above 24 that it cannot reject at any shift. -/
theorem logarithmic_adaptive_paired_sieve_survivors
    (D : ℕ → ℕ → Finset ℕ)
    (hcap : ∀ n k d : ℕ, d ∈ D n k → d ≤ Nat.log 16 n) :
    {n : ℕ | 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
      (pairedTestedDivisors (D n k) (n - k)).card ≤ k + 2}.Infinite := by
  apply (eventual_logarithmic_adaptive_paired_sieve_survivors 0 D
    (fun n _ => hcap n)).mono
  intro n hn
  exact hn.2

/-- The same result with a separate arbitrary endpoint-dependent cap. -/
theorem adaptive_cap_paired_sieve_survivors
    (B : ℕ → ℕ) (D : ℕ → ℕ → Finset ℕ)
    (hB : ∀ n : ℕ, B n ≤ Nat.log 16 n)
    (hD : ∀ n k d : ℕ, d ∈ D n k → d ≤ B n) :
    {n : ℕ | 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
      (pairedTestedDivisors (D n k) (n - k)).card ≤ k + 2}.Infinite := by
  apply logarithmic_adaptive_paired_sieve_survivors D
  intro n k d hd
  exact (hD n k d hd).trans (hB n)

/-- The originally proposed base-256 cap follows from the stronger
elementary base-16 result. -/
theorem base256_adaptive_paired_sieve_survivors
    (D : ℕ → ℕ → Finset ℕ)
    (hcap : ∀ n k d : ℕ, d ∈ D n k → d ≤ Nat.log 256 n) :
    {n : ℕ | 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
      (pairedTestedDivisors (D n k) (n - k)).card ≤ k + 2}.Infinite := by
  apply logarithmic_adaptive_paired_sieve_survivors D
  intro n k d hd
  exact (hcap n k d hd).trans
    (Nat.log_anti_left (by decide : 1 < 16) (by decide : 16 ≤ 256))

#print axioms primorialWheel_pos
#print axioms dvd_primorialWheel
#print axioms primorialWheel_le_16_pow
#print axioms log_primorialWheel_le
#print axioms paired_sieve_passes_primorialWheel
#print axioms eventual_logarithmic_adaptive_paired_sieve_survivors
#print axioms logarithmic_adaptive_paired_sieve_survivors
#print axioms adaptive_cap_paired_sieve_survivors
#print axioms base256_adaptive_paired_sieve_survivors

end Erdos647AdaptiveBoundary

