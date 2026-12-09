import Mathlib.NumberTheory.Bertrand
import PrimeDigits
import PrimeWordBuilder

namespace DenseSidon.MixedRadix

private theorem modulus_exists (j : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 2^(2*j+1) < q ∧ q ≤ 2^(2*j+2) := by
  obtain ⟨q,hprime,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(2*j+1)) (by positivity)
  refine ⟨q,hprime,hl,?_⟩
  rw [show 2*j+2=(2*j+1)+1 by omega,Nat.pow_succ,Nat.mul_comm (_^_) 2]
  exact hu

noncomputable def primeModulus (j : ℕ) : ℕ := Classical.choose (modulus_exists j)

theorem primeModulus_spec (j : ℕ) :
    (primeModulus j).Prime ∧ 2^(2*j+1) < primeModulus j ∧ primeModulus j ≤ 2^(2*j+2) :=
  Classical.choose_spec (modulus_exists j)

private theorem coprime_modulus (i j : ℕ) (h : j < i) : Nat.Coprime (primeModulus i) (primeModulus j) := by
  have hi := primeModulus_spec i
  have hj := primeModulus_spec j
  have lt : primeModulus j < primeModulus i :=
    lt_of_le_of_lt (le_trans hj.2.2 (Nat.pow_le_pow_right (by decide) (by omega))) hi.2.1
  exact (Nat.coprime_primes hi.1 hj.1).2 (Ne.symm (Nat.ne_of_lt lt))

def largePrime (p : ℕ) : Prop := p.Prime ∧ 2^50 ≤ p

private theorem product_labels (a b c d : ℕ)
    (ha : largePrime a) (_hb : largePrime b) (hc : largePrime c) (hd : largePrime d)
    (eq : a*b=c*d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have div : a ∣ c*d := eq ▸ (dvd_mul_right a b)
  rcases ha.1.dvd_mul.mp div with ac | ad
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha.1 hc.1).mp ac
    exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.1.pos eq⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha.1 hd.1).mp ad
    exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.1.pos (eq.trans (Nat.mul_comm _ _))⟩

private theorem read_prime (p : ℕ) (hp : largePrime p) (j : ℕ) (hj : j<primeHeight p) :
    ∃ e, primeModulus j<e ∧ e<2*primeModulus j ∧
      p%primeModulus j=DenseSidon.PrimeDigits.base (primeModulus j)^e%primeModulus j := by
  have spec := primeModulus_spec j
  have small := active_modulus_lt_label hp.2 hj spec.2.2
  apply (DenseSidon.PrimeDigits.base_spec spec.1).2
  intro hz
  have eq := (Nat.prime_dvd_prime_iff_eq spec.1 hp.1).mp (Nat.dvd_of_mod_eq_zero hz)
  omega

noncomputable def concreteCode : Code :=
  realize primeModulus (fun j => DenseSidon.PrimeDigits.base (primeModulus j)) largePrime
    (fun j => (primeModulus_spec j).2.1) coprime_modulus read_prime product_labels

theorem concrete_upper (j : ℕ) : concreteCode.q j ≤ 2^(2*j+2) := (primeModulus_spec j).2.2

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.concreteCode
#print axioms DenseSidon.MixedRadix.concrete_upper
