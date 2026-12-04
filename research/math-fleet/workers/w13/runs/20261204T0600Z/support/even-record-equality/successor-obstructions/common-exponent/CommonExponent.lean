module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic

/-! Uncompiled research draft. Exact finite prime certificate bridge for
common-exponent neighbors. Primitive divisor existence is not assumed as an axiom. -/
@[expose] public section
namespace W13CommonExponent

theorem tau_ge_of_prime_set {b : ℕ} (hb : b ≠ 0) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ b) :
    2^S.card ≤ b.divisors.card := by
  have hs : S ⊆ b.primeFactors := by
    intro p hm
    exact Nat.mem_primeFactors.mpr ⟨hp p hm, hd p hm, hb⟩
  have hc : S.card ≤ b.primeFactors.card := Finset.card_le_card hs
  apply (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hc).trans
  rw [Nat.card_divisors hb]
  calc
    2^b.primeFactors.card = ∏ _p ∈ b.primeFactors, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ b.primeFactors, (b.factorization p+1) := by
      apply Finset.prod_le_prod'
      intro p hm
      have hne : b.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hm
      omega

/-- The full contribution of an old coprime odd core and the dyadic part
is retained when new distinct primes are supplied in a third factor. -/
theorem weighted_certificate {v c b : ℕ} (hb : b ≠ 0)
    (h2 : ((2:ℕ)^v).Coprime (c*b)) (hcb : c.Coprime b)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ b) :
    (v+1)*c.divisors.card*2^S.card ≤ ((2:ℕ)^v*(c*b)).divisors.card := by
  have hcount := tau_ge_of_prime_set hb S hp hd
  rw [h2.card_divisors_mul, hcb.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two]
  simp only [Finset.card_map, Finset.card_range]
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)

/-- Uniform score inequality; equality at a predecessor already prevents
strictness, while a strict excess invalidates the endpoint. -/
theorem strict_predecessor_budget {r A L : ℕ} (hA : 0 < A) (hr : A < r)
    (hL : L ≤ (r-A).divisors.card)
    (hstrict : ∀ m : ℕ, m < r → m+m.divisors.card < r+r.divisors.card) :
    L < r.divisors.card + A := by
  have h := hstrict (r-A) (by omega)
  omega

theorem successor_budget {r A n L : ℕ} (hA : 0 < A) (hn : r+A < n)
    (heq : r+r.divisors.card = n+2)
    (hL : L ≤ (r+A).divisors.card)
    (hgood : ∀ m : ℕ, m < n → m+m.divisors.card ≤ n+2) :
    L+A ≤ r.divisors.card := by
  have h := hgood (r+A) hn
  omega

theorem seed_pow_period : 527^60 % 360360 = 1 := by norm_num

theorem seed_residue :
    (512*527^20 + 10*2301^2-2) % 360360 = 0 := by norm_num

#print axioms tau_ge_of_prime_set
#print axioms weighted_certificate
#print axioms strict_predecessor_budget
#print axioms successor_budget
#print axioms seed_pow_period
#print axioms seed_residue

end W13CommonExponent
