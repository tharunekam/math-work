import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! An explicit primorial lower bound for the high-factor-count range of the sieve. -/

namespace W91.PrimorialSieveGrowth

/-- Replacing missing small factors by elements of size at least b gives
a quantitative comparison without choosing an ordering of the factors. -/
theorem product_growth (A S : Finset ℕ) (b : ℕ) (hn : A.card ≤ S.card)
    (hA : ∀ p ∈ A, p ≤ b) (hS : ∀ p ∈ S, p ∉ A → b ≤ p) :
    (∏ p ∈ A, p) * b^(S.card-A.card) ≤ ∏ p ∈ S, p := by
  let I := A ∩ S
  have hIA : I ⊆ A := Finset.inter_subset_left
  have hIS : I ⊆ S := Finset.inter_subset_right
  have hcount : (A \ I).card+(S.card-A.card) = (S \ I).card := by
    have h₁ := Finset.card_sdiff_add_card_eq_card hIA
    have h₂ := Finset.card_sdiff_add_card_eq_card hIS
    omega
  have hleft : (∏ p ∈ A \ I, p) ≤ b^(A \ I).card :=
    Finset.prod_le_pow_card _ _ _ (fun p hp => hA p (Finset.mem_sdiff.mp hp).1)
  have hright : b^(S \ I).card ≤ ∏ p ∈ S \ I, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    obtain ⟨hs,hnI⟩ := Finset.mem_sdiff.mp hp
    exact hS p hs (fun ha => hnI (Finset.mem_inter.mpr ⟨ha,hs⟩))
  have hscale : (∏ p ∈ A \ I, p) * b^(S.card-A.card) ≤ ∏ p ∈ S \ I, p := by
    calc
      _ ≤ b^(A \ I).card * b^(S.card-A.card) := Nat.mul_le_mul_right _ hleft
      _ = b^(S \ I).card := by rw [← pow_add,hcount]
      _ ≤ _ := hright
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hIA,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hIS]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    Nat.mul_le_mul_right (∏ p ∈ I, p) hscale

private def firstFourteen := (Finset.range 47).filter Nat.Prime

private theorem small_primes :
    firstFourteen.card = 14 ∧ (∏ p ∈ firstFourteen, p) = 13082761331670030 := by decide

/-- The high-factor branch of the sieve has a uniform and rapidly growing
lower bound on the modulus, including the exact numerical base. -/
theorem high_prime_factor_product (m : ℕ) (hm : 0 < m) (hw : 14 ≤ m.primeFactors.card) :
    13082761331670030 * 47^(m.primeFactors.card-14) ≤ m := by
  have h := product_growth firstFourteen m.primeFactors 47
    (small_primes.1.trans_le hw)
    (fun p hp => (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le)
    (fun p hp hsmall => by
      have hprime := (Nat.mem_primeFactors.mp hp).1
      by_contra! hlt
      exact hsmall (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hprime⟩))
  rw [small_primes.1,small_primes.2] at h
  exact h.trans (Nat.le_of_dvd hm (Finset.prod_primes_dvd m
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.prime)
    (fun p hp => (Nat.mem_primeFactors.mp hp).2.1)))

private theorem power_sq (b n : ℕ) : (b^n)^2 = (b^2)^n := by
  rw [← pow_mul,Nat.mul_comm n 2,pow_mul]

/-- The 14-factor base bound scales faster than the required factor 25/4
at each later step. The integer statement avoids rounding square roots. -/
theorem quadratic_order_growth (q : ℕ) (hq : 2 ≤ q)
    (hw : 14 ≤ (q^2-1).primeFactors.card) :
    79121025 * 25^((q^2-1).primeFactors.card-14) <
      q * 4^((q^2-1).primeFactors.card-14) := by
  let n := (q^2-1).primeFactors.card-14
  have hq2 : 1 < q^2 := by nlinarith
  have hmod := high_prime_factor_product (q^2-1) (by omega) hw
  have hstrict : 13082761331670030 * 47^n < q^2 := by
    change 13082761331670030 * 47^n ≤ q^2-1 at hmod
    omega
  have hbase : (79121025:ℕ)^2 ≤ 13082761331670030 := by decide
  have hrate : (625:ℕ)^n ≤ 752^n := Nat.pow_le_pow_left (by decide) n
  have h25 : ((25:ℕ)^n)^2 = 625^n := power_sq 25 n
  have h4 : ((4:ℕ)^n)^2 = 16^n := power_sq 4 n
  have hsq : (79121025*25^n)^2 < (q*4^n)^2 := by
    calc
      _ = 79121025^2 * 625^n := by rw [mul_pow,h25]
      _ ≤ 13082761331670030 * 752^n := Nat.mul_le_mul hbase hrate
      _ = (13082761331670030 * 47^n) * 16^n := by
        rw [show (752:ℕ) = 47*16 by decide,mul_pow,mul_assoc]
      _ < q^2 * 16^n := Nat.mul_lt_mul_of_pos_right hstrict (by positivity)
      _ = (q*4^n)^2 := by rw [mul_pow,h4]
  change 79121025 * 25^n < q * 4^n
  by_contra! hbad
  exact (not_le_of_gt hsq) (Nat.pow_le_pow_left hbad 2)

end W91.PrimorialSieveGrowth
