import PacketTransfer
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.GCD.BigOperators

/-! Uniform short coverings of row indices using odd prime divisors of successive odd numbers. -/

namespace Fleet687.Progression

/-- All odd primes up to the odd endpoint of the packet. -/
def oddPacketPrimes (k : ℕ) : Finset ℕ := (Nat.primesLE (2*k+1)).erase 2

/-- The numbers 3,5,...,2k+1 supply a covering of every row index from zero to k−1.
For each odd prime the forbidden row residue is (q−3)/2. -/
theorem odd_packet (k t : ℕ) (ht : t < k) :
    ∃ q ∈ oddPacketPrimes k, t ≡ (q-3)/2 [MOD q] := by
  let q := (2*t+3).minFac
  have prime : q.Prime := Nat.minFac_prime (by omega)
  have divides : q ∣ 2*t+3 := Nat.minFac_dvd _
  have upper : q ≤ 2*t+3 := Nat.le_of_dvd (by omega) divides
  have odd : q ≠ 2 := by
    intro same
    rw [same] at divides
    have even := Nat.mod_eq_zero_of_dvd divides
    omega
  have qodd : q%2=1 := prime.eq_two_or_odd.resolve_left odd
  have base : 3 ≤ q := by have := prime.two_le; omega
  have identity : 2*((q-3)/2)+3=q := by omega
  have hmod : 2*t+3 ≡ 2*((q-3)/2)+3 [MOD q] := by
    rw [identity]
    exact (Nat.modEq_zero_iff_dvd.mpr divides).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  have cop := (Nat.coprime_primes prime Nat.prime_two).mpr odd
  exact ⟨q, Finset.mem_erase.mpr ⟨odd, Nat.mem_primesLE.mpr ⟨by omega, prime⟩⟩,
    Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one (Nat.ModEq.add_right_cancel' 3 hmod)⟩

theorem next_prime_bound_odd_packet {x z p k : ℕ} (two : 2 ≤ z) (old : 2*k+1 ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q=p)
    (gap : Erdos687.Y z+1 < (2*p)*(k+1)) :
    Erdos687.Y x < 2*(Erdos687.Y z+1)+(2*p)*((∏ q ∈ oddPacketPrimes k, q)-k-1) := by
  have facts (q : ℕ) (hq : q ∈ oddPacketPrimes k) : q ≤ z ∧ q.Prime ∧ q ≠ 2 := by
    obtain ⟨odd, hp⟩ := Finset.mem_erase.mp hq
    obtain ⟨small, pr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨small.trans old, pr, odd⟩
  have cop : (∏ q ∈ oddPacketPrimes k, q).Coprime (2*p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    obtain ⟨small, pr, odd⟩ := facts q hq
    exact ((Nat.coprime_primes pr Nat.prime_two).mpr odd).mul_right
      ((Nat.coprime_primes pr prime).mpr (by omega))
  exact next_prime_bound_of_packet two zp prime only (fun q hq => (facts q hq).1)
    (fun q hq => (facts q hq).2.1) cop (fun q => (q-3)/2) (odd_packet k) gap

/-- A closed elementary bound without a variable finite product. -/
theorem next_prime_bound_exponential {x z p k : ℕ} (two : 2 ≤ z) (old : 2*k+1 ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q=p)
    (gap : Erdos687.Y z+1 < (2*p)*(k+1)) :
    Erdos687.Y x < 2*(Erdos687.Y z+1)+(2*p)*4^(2*k+1) := by
  have bounded := next_prime_bound_odd_packet two old zp prime only gap
  have product : (∏ q ∈ oddPacketPrimes k, q) ≤ primorial (2*k+1) := by
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 2 _)
    intro q hq _
    exact (Nat.prime_of_mem_primesLE hq).one_le
  have D : (∏ q ∈ oddPacketPrimes k, q)-k-1 ≤ 4^(2*k+1) := by
    have h := primorial_le_four_pow (2*k+1)
    omega
  exact bounded.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left (2*p) D) _)

/-- The quotient selects the first admissible width directly from the old gap.
Only the availability of its small odd primes remains to check. -/
theorem next_prime_bound_gap_quotient {x z p : ℕ} (two : 2 ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q=p)
    (old : 2*((Erdos687.Y z+1)/(2*p))+1 ≤ z) :
    Erdos687.Y x < 2*(Erdos687.Y z+1)+(2*p)*4^(2*((Erdos687.Y z+1)/(2*p))+1) := by
  apply next_prime_bound_exponential two old zp prime only
  have pos : 0 < 2*p := by omega
  have remain := Nat.mod_lt (Erdos687.Y z+1) pos
  have split := Nat.div_add_mod (Erdos687.Y z+1) (2*p)
  rw [Nat.mul_add, Nat.mul_one]
  omega

#print axioms odd_packet
#print axioms next_prime_bound_odd_packet
#print axioms next_prime_bound_exponential
#print axioms next_prime_bound_gap_quotient

end Fleet687.Progression
