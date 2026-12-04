module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bertrand

/-!
# An unconditional quantitative limit of rough-cofactor bounds

At every dyadic cutoff b = 2^a with a >= 4 there is a positive b-rough
integer q <= 16^b with exactly 4*b divisors. These are abstract cofactors;
the theorem does not say they occur simultaneously at any wheel endpoint.
-/

@[expose] public section

namespace Erdos647RoughSizeBarrier

open Finset

/-- One prime in each successive dyadic interval, using Bertrand's theorem. -/
noncomputable def dyadicPrime (i : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (2 ^ i) (by positivity))

theorem dyadicPrime_spec (i : ℕ) :
    (dyadicPrime i).Prime ∧ 2 ^ i < dyadicPrime i ∧ dyadicPrime i ≤ 2 ^ (i + 1) := by
  have h := Classical.choose_spec
    (Nat.exists_prime_lt_and_le_two_mul (2 ^ i) (by positivity))
  simpa only [dyadicPrime, pow_succ, Nat.mul_comm] using h

theorem dyadicPrime_strictMono : StrictMono dyadicPrime := by
  intro i j hij
  exact (dyadicPrime_spec i).2.2.trans_lt
    ((Nat.pow_le_pow_right (by decide) (by omega : i + 1 ≤ j)).trans_lt
      (dyadicPrime_spec j).2.1)

/-- A squarefree product of primes chosen in separate dyadic intervals. -/
noncomputable def roughProduct (a r : ℕ) : ℕ :=
  ∏ i ∈ range r, dyadicPrime (a + i)

theorem roughProduct_pos (a r : ℕ) : 0 < roughProduct a r := by
  apply Finset.prod_pos
  intro i hi
  exact (dyadicPrime_spec (a + i)).1.pos

theorem roughProduct_rough (a r : ℕ) {p : ℕ} (hp : p.Prime) (hpa : p ≤ 2 ^ a) :
    ¬p ∣ roughProduct a r := by
  apply hp.coprime_iff_not_dvd.mp
  apply Nat.Coprime.prod_right
  intro i hi
  apply (Nat.coprime_primes hp (dyadicPrime_spec (a + i)).1).mpr
  apply Nat.ne_of_lt
  exact hpa.trans_lt
    ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right a i)).trans_lt
      (dyadicPrime_spec (a + i)).2.1)

theorem roughProduct_sigma (a r : ℕ) :
    ArithmeticFunction.sigma 0 (roughProduct a r) = 2 ^ r := by
  have hpair : ((range r : Finset ℕ) : Set ℕ).Pairwise
      (fun i j => (dyadicPrime (a + i)).Coprime (dyadicPrime (a + j))) := by
    intro i hi j hj hij
    apply (Nat.coprime_primes (dyadicPrime_spec (a + i)).1
      (dyadicPrime_spec (a + j)).1).mpr
    intro heq
    exact hij (Nat.add_left_cancel (dyadicPrime_strictMono.injective heq))
  unfold roughProduct
  rw [ArithmeticFunction.IsMultiplicative.map_prod
    (fun i => dyadicPrime (a + i)) ArithmeticFunction.isMultiplicative_sigma (range r) hpair]
  calc
    ∏ i ∈ range r, ArithmeticFunction.sigma 0 (dyadicPrime (a + i)) =
        ∏ _i ∈ range r, 2 := by
      apply prod_congr rfl
      intro i hi
      simpa using ArithmeticFunction.sigma_zero_apply_prime_pow
        (i := 1) (dyadicPrime_spec (a + i)).1
    _ = 2 ^ r := by simp

theorem roughProduct_le (a r : ℕ) : roughProduct a r ≤ 2 ^ ((a + r) * r) := by
  calc
    roughProduct a r ≤ ∏ _i ∈ range r, 2 ^ (a + r) := by
      apply prod_le_prod'
      intro i hi
      exact (dyadicPrime_spec (a + i)).2.2.trans
        (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hi; omega))
    _ = (2 ^ (a + r)) ^ r := by simp
    _ = 2 ^ ((a + r) * r) := (pow_mul _ _ _).symm

theorem quadratic_le_two_mul_pow {a : ℕ} (ha : 4 ≤ a) :
    (a + 1) * (a + 2) ≤ 2 * 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ]
    have hstep : (a + 2) * (a + 3) ≤ 2 * ((a + 1) * (a + 2)) := by nlinarith
    nlinarith

/-- Roughness, positivity, and even the stronger size cap 16^b do not
force a linear divisor-count bound. This is a quantitative counterfamily
of abstract cofactors, not an assertion about a shared wheel endpoint. -/
theorem bounded_rough_cofactor_counterfamily (a : ℕ) (ha : 4 ≤ a) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 16 ^ (2 ^ a) ∧
      (∀ p : ℕ, p.Prime → p ≤ 2 ^ a → ¬p ∣ q) ∧
      ArithmeticFunction.sigma 0 q = 4 * 2 ^ a ∧
      2 ^ a + 2 < ArithmeticFunction.sigma 0 q := by
  refine ⟨roughProduct a (a + 2), roughProduct_pos _ _, ?_, ?_, ?_, ?_⟩
  · calc
      roughProduct a (a + 2) ≤ 2 ^ ((a + (a + 2)) * (a + 2)) := roughProduct_le _ _
      _ ≤ 2 ^ (4 * 2 ^ a) := by
        apply Nat.pow_le_pow_right (by decide)
        have h := quadratic_le_two_mul_pow ha
        nlinarith
      _ = 16 ^ (2 ^ a) := by rw [pow_mul]; norm_num
  · intro p hp hpa
    exact roughProduct_rough a (a + 2) hp hpa
  · rw [roughProduct_sigma, pow_add]
    norm_num [Nat.mul_comm]
  · rw [roughProduct_sigma, pow_add]
    have hpos : 0 < 2 ^ a := by positivity
    norm_num
    omega

#print axioms dyadicPrime_spec
#print axioms dyadicPrime_strictMono
#print axioms roughProduct_rough
#print axioms roughProduct_sigma
#print axioms roughProduct_le
#print axioms quadratic_le_two_mul_pow
#print axioms bounded_rough_cofactor_counterfamily

end Erdos647RoughSizeBarrier
