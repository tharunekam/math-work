import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import SeedForestAllocation

/-! Canonical input for the repeated-53 two-seed forest. The two erased primes
are the only exceptional primes. No residue restrictions on other primes are
needed for the balance, either valuation total, or the seven-prime membership. -/
namespace SeedForestUnitaryInput

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- All simple odd prime factors in the unitary-perfect application. -/
def simplePrimes (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).erase 53

private theorem erased_eq (n : ℕ) :
    (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) = simplePrimes n := by
  ext p
  simp [simplePrimes, and_comm, and_left_comm, and_assoc]

theorem mem_simple {n p : ℕ} (hn : n ≠ 0) : p ∈ simplePrimes n ↔
    p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 53 := by
  simp only [simplePrimes, Finset.mem_erase, Nat.mem_primeFactors]
  tauto

/-- Export the exact multiplication order used by the supplier and allocation modules. -/
theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    (2 ^ padicValNat 2 n + 1) * (53 ^ n.factorization 53 + 1) *
      (∏ p ∈ simplePrimes n, (p+1)) =
    2 ^ (padicValNat 2 n + 1) * 53 ^ n.factorization 53 * ∏ p ∈ simplePrimes n, p := by
  obtain ⟨h53, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hr
  have hp : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h53, hn.2.ne'⟩
  obtain ⟨_, eqn⟩ := kernel_balance_one hn hp (by decide) hsimple
  rw [erased_eq n, Nat.factorization_def n Nat.prime_two, Nat.add_comm 1 (53^n.factorization 53)] at eqn
  exact eqn

theorem thirteen_seed {a : ℕ} (ha : a % 4 = 2) (h3 : 3 ∣ a) : 13 ∣ 2^a+1 := by
  have r : a % 12 = 6 := by omega
  have per : Nat.ModEq 13 (2^12) 1 := by decide
  have red : Nat.ModEq 13 (2^a) (2^(a%12)) := by
    have h := (per.pow (a/12)).mul_right (2^(a%12))
    simpa only [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] using h
  rw [r] at red
  exact Nat.modEq_zero_iff_dvd.mp ((red.add_right 1).trans (by decide))

private theorem second_two (e : ℕ) : (53^e+1).factorization 2 = 1 := by
  have hm : (53^e : ℕ) % 4 = 1 := by
    simpa [Nat.ModEq] using (show Nat.ModEq 4 53 1 from by decide).pow e
  have hp : 0 < 53^e+1 := by positivity
  have hd : (2 : ℕ) ∣ 53^e+1 := by omega
  have hpos := Nat.prime_two.factorization_pos_of_dvd hp.ne' hd
  have not_four : ¬ (2 : ℕ)^2 ∣ 53^e+1 := by norm_num; omega
  have hsmall : ¬ 2 ≤ (53^e+1).factorization 2 :=
    fun h => not_four ((Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mpr h)
  omega

private theorem product_exp (S : Finset ℕ) (f : ℕ → ℕ) (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : ∀ p ∈ S, 0 < f p) :
    (x*y*∏ p ∈ S, f p).factorization 2 =
      x.factorization 2 + y.factorization 2 + ∑ p ∈ S, (f p).factorization 2 := by
  have hz : (∏ p ∈ S, f p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne'
  rw [Nat.factorization_mul (mul_ne_zero hx hy) hz, Finsupp.add_apply,
    Nat.factorization_mul hx hy, Finsupp.add_apply, SeedForestSuppliers.product_exponent hs 2]

/-- The repeated prime and the normalized second seed each contribute an explicit
2-adic exponent. The remaining budget is exactly the sum of the simple slots. -/
theorem internal_two_total (P : Finset ℕ) (a e : ℕ) (ha : 0 < a)
    (primes : ∀ p ∈ P, Nat.Prime p) (away : ∀ p ∈ P, p ≠ 2)
    (bal : (2^a+1)*(53^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*53^e*∏ p ∈ P, p) :
    (∑ p ∈ P, (p+1).factorization 2) = a := by
  have clearU : ¬ 2 ∣ 2^a+1 := by
    intro d
    have even : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
    exact (by decide : ¬ (2:ℕ) ∣ 1) (by simpa using Nat.dvd_sub d even)
  have clear53 : ¬ (2:ℕ) ∣ 53^e := fun hd => (by decide : ¬ (2:ℕ) ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hd)
  have clearP : (∑ p ∈ P, p.factorization 2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact away p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (primes p hp)).mp h).symm
  have left := product_exp P (fun p => p+1) (2^a+1) (53^e+1)
    (by positivity) (by positivity) (fun p _ => Nat.succ_pos p)
  have right := product_exp P id (2^(a+1)) (53^e) (by positivity) (by positivity) (fun p hp => (primes p hp).pos)
  simp only [id_eq] at right
  simp only [Nat.factorization_eq_zero_of_not_dvd clearU, second_two, zero_add] at left
  simp only [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd clear53,
    clearP, add_zero] at right
  have total := left.symm.trans ((congrArg (fun v : ℕ => v.factorization 2) bal).trans right)
  omega

/-- Reusable collection of the canonical forest input facts. -/
structure Input (n : ℕ) : Prop where
  positive : 0 < n
  a_positive : 0 < padicValNat 2 n
  e_positive : 0 < n.factorization 53
  primes : ∀ p ∈ simplePrimes n, p.Prime
  away_two : ∀ p ∈ simplePrimes n, p ≠ 2
  away_53 : ∀ p ∈ simplePrimes n, p ≠ 53
  exponent_one : ∀ p ∈ simplePrimes n, n.factorization p = 1
  core_subset : ({3,5,7,13,127,211,421} : Finset ℕ) ⊆ simplePrimes n
  integer_balance : (2 ^ padicValNat 2 n + 1) * (53 ^ n.factorization 53 + 1) *
      (∏ p ∈ simplePrimes n, (p+1)) =
    2 ^ (padicValNat 2 n + 1) * 53 ^ n.factorization 53 * ∏ p ∈ simplePrimes n, p
  seed_five : 5 ∣ 2 ^ padicValNat 2 n + 1
  seed_thirteen : 3 ∣ padicValNat 2 n → 13 ∣ 2 ^ padicValNat 2 n + 1
  first_away_53 : ¬ 53 ∣ 2 ^ padicValNat 2 n + 1
  second_away_53 : ¬ 53 ∣ (53 ^ n.factorization 53 + 1)/2
  sum_two : (∑ p ∈ simplePrimes n, (p+1).factorization 2) = padicValNat 2 n
  sum_53 : (∑ p ∈ simplePrimes n, (p+1).factorization 53) = n.factorization 53

theorem of_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (core_dvd : ∀ p ∈ ({3,5,7,13,127,211,421} : Finset ℕ), p ∣ n)
    (ha : padicValNat 2 n % 4 = 2) (ha13 : ¬ 13 ∣ padicValNat 2 n) : Input n := by
  obtain ⟨h53,hs⟩ := simple_of_unique_repeated hn.2.ne' hr
  have h53p : Nat.Prime 53 := by decide
  have aPos : 0 < padicValNat 2 n := by omega
  have mem (p : ℕ) (hp : p ∈ simplePrimes n) := (mem_simple hn.2.ne').mp hp
  have prime (p : ℕ) (hp : p ∈ simplePrimes n) := (mem p hp).1
  have ht (p : ℕ) (hp : p ∈ simplePrimes n) := (mem p hp).2.2.1
  have hz (p : ℕ) (hp : p ∈ simplePrimes n) := (mem p hp).2.2.2
  have one (p : ℕ) (hp : p ∈ simplePrimes n) : n.factorization p = 1 :=
    hs p (Nat.mem_primeFactors.mpr ⟨prime p hp, (mem p hp).2.1, hn.2.ne'⟩) (ht p hp) (hz p hp)
  have core : ({3,5,7,13,127,211,421} : Finset ℕ) ⊆ simplePrimes n := by
    intro p hp
    apply (mem_simple hn.2.ne').mpr
    have good : ∀ q ∈ ([3,5,7,13,127,211,421] : List ℕ), Nat.Prime q ∧ q ≠ 2 ∧ q ≠ 53 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hm : p ∈ ([3,5,7,13,127,211,421] : List ℕ) := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] using hp
    obtain ⟨pr, nt, nz⟩ := good p hm
    exact ⟨pr, core_dvd p hp, nt, nz⟩
  have b := balance hn hr
  obtain ⟨noU,noV⟩ := SeedForestAllocation.seeds_53_clear _ (n.factorization 53) ha13
  exact ⟨hn.2, aPos, h53p.factorization_pos_of_dvd hn.2.ne' h53, prime, ht, hz, one, core,
    b, five_dvd_two_pow_add_one ha, thirteen_seed ha, noU, noV,
    internal_two_total _ _ _ aPos prime ht b, SeedForestAllocation.internal_53_total _ _ _ prime hz ha13 b⟩

end SeedForestUnitaryInput
