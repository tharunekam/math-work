import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum

/-! The prime-power product identity for unitary perfect numbers implies the
divisibility, ordinary components, and binary valuation estimates used in the
outside-prime count. -/
namespace OutsidePrimeBalance

open scoped BigOperators

def component (n p : ℕ) : ℕ := 1 + p ^ n.factorization p

def Balance (n : ℕ) : Prop := (∏ p ∈ n.primeFactors, component n p) = 2*n

def Unique53 (n : ℕ) : Prop := ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53

def oddFactors (n : ℕ) : Finset ℕ := n.primeFactors.erase 2

theorem single_dvd {n p : ℕ} (balance : Balance n) (hp : p ∈ n.primeFactors) :
    component n p ∣ 2*n := balance ▸ Finset.dvd_prod_of_mem (component n) hp

theorem pair_dvd {n q r : ℕ} (balance : Balance n)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : q ≠ r) :
    component n q * component n r ∣ 2*n := by
  rw [← balance, ← Finset.prod_pair hne]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)

theorem odd_into_n {n p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) (dv : p ∣ 2*n) : p ∣ n :=
  (hp.dvd_mul.mp dv).resolve_left (fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))

theorem ordinary_eq {n q : ℕ} (hn : n ≠ 0) (unique : Unique53 n)
    (hq : q ∈ n.primeFactors) (q2 : q ≠ 2) (q53 : q ≠ 53) : component n q = q+1 := by
  obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hq
  have lower : 1 ≤ n.factorization q := (prime.pow_dvd_iff_le_factorization hn).mp (by simpa using divides)
  have upper : ¬2 ≤ n.factorization q :=
    fun h => q53 ((unique q).mp ⟨prime,q2,(prime.pow_dvd_iff_le_factorization hn).mpr h⟩)
  simp [component,show n.factorization q = 1 by omega,Nat.add_comm]

theorem repeat_mem {n : ℕ} (hn : n ≠ 0) (unique : Unique53 n) : 53 ∈ n.primeFactors := by
  have sq := ((unique 53).mpr rfl).2.2
  exact Nat.mem_primeFactors.mpr ⟨by decide,(by decide : 53 ∣ 53^2).trans sq,hn⟩

theorem binary_mem {n : ℕ} (hn : n ≠ 0) (aMod : n.factorization 2 % 4 = 2) :
    2 ∈ n.primeFactors := by
  have pw : 2^1 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by simpa using pw,hn⟩

theorem five_in_binary {a : ℕ} (h : a%4 = 2) : 5 ∣ 1+2^a := by
  have form : a=4*(a/4)+2 := by omega
  have r : 2^(4*(a/4)+2) ≡ 4 [MOD 5] := by
    rw [pow_add,pow_mul]
    have e := ((show 2^4 ≡ 1 [MOD 5] by decide).pow (a/4)).mul_right (2^2)
    simpa only [one_pow,one_mul, show (2:ℕ)^2 = 4 by decide] using e
  have e : 5 ∣ 1+2^(4*(a/4)+2) := Nat.dvd_of_mod_eq_zero (by
    change 2^(4*(a/4)+2)%5=4 at r
    omega)
  simpa only [← form] using e

theorem small_primes {n : ℕ} (hn : n ≠ 0) (balance : Balance n) (unique : Unique53 n)
    (aMod : n.factorization 2 % 4 = 2) : 3 ∈ n.primeFactors ∧ 5 ∈ n.primeFactors := by
  have five : 5 ∣ 2*n := (five_in_binary aMod).trans (single_dvd balance (binary_mem hn aMod))
  have m5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,odd_into_n (by decide) (by decide) five,hn⟩
  have f5 := single_dvd balance m5
  rw [ordinary_eq hn unique m5 (by decide) (by decide)] at f5
  have d3 : 3 ∣ 2*n := (by decide : 3 ∣ 5+1).trans f5
  exact ⟨Nat.mem_primeFactors.mpr ⟨by decide,odd_into_n (by decide) (by decide) d3,hn⟩,m5⟩

/-- The ordinary prime 3 supplies a second factor of 2. Every other odd
prime component supplies at least one. -/
theorem odd_count_le_binary {n : ℕ} (hn : n ≠ 0) (balance : Balance n) (unique : Unique53 n)
    (m3 : 3 ∈ n.primeFactors) : (oddFactors n).card ≤ n.factorization 2 := by
  let S := oddFactors n
  have m : 3 ∈ S := Finset.mem_erase.mpr ⟨by decide,m3⟩
  have twoPart (p : ℕ) (hp : p ∈ S.erase 3) : 2 ∣ component n p := by
    obtain ⟨np,mp⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
    have odd := (Nat.mem_primeFactors.mp mp).1.odd_of_ne_two np
    rw [component, Nat.add_comm, ← even_iff_two_dvd]
    exact (odd.pow (n := n.factorization p)).add_one
  have d : 2^(S.erase 3).card ∣ ∏ p ∈ S.erase 3, component n p := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ => 2) (component n) twoPart
  have part : 4 * 2^(S.erase 3).card ∣ ∏ p ∈ S, component n p := by
    rw [← Finset.mul_prod_erase S (component n) m, ordinary_eq hn unique m3 (by decide) (by decide)]
    exact Nat.mul_dvd_mul_left 4 d
  have total := part.trans ((Finset.prod_dvd_prod_of_subset S n.primeFactors (component n)
    (Finset.erase_subset ..)).trans (dvd_of_eq balance))
  have card : S.card = (S.erase 3).card+1 := (Finset.card_erase_add_one m).symm
  have cancel : 2 * 2^S.card ∣ 2*n := by
    rw [card,pow_succ, show 2*(2^(S.erase 3).card*2) = 4*2^(S.erase 3).card by ring]
    exact total
  have v := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) cancel
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp v

end OutsidePrimeBalance
