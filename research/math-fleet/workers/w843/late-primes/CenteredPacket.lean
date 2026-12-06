import UniversalPacket
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring

/-! Centering the odd progression halves the bound on its ordinary prime factors.
Two new odd primes cover the exceptional values −1 and 1. -/

namespace Fleet687.Progression

def centerSmall (k : ℕ) : Finset ℕ := (Nat.primesLE (k+1)).erase 2

def centerPrimes (k b c : ℕ) : Finset ℕ := insert b (insert c (centerSmall k))

def centerResidue (k b c q : ℕ) : ℕ :=
  if q=b then k/2 else if q=c then k/2-1 else k/2+(q-1)/2

private theorem divisor_in_center {n k : ℕ} (large : 3 ≤ n) (small : n ≤ k+1)
    (odd : n%2=1) : ∃ q ∈ centerSmall k, q ∣ n := by
  let q := n.minFac
  have prime : q.Prime := Nat.minFac_prime (by omega)
  have divides : q ∣ n := Nat.minFac_dvd n
  have lower := Nat.le_of_dvd (show 0<n by omega) divides
  have oddq : q ≠ 2 := by
    intro eq
    rw [eq] at divides
    have h := Nat.mod_eq_zero_of_dvd divides
    omega
  exact ⟨q, Finset.mem_erase.mpr ⟨oddq, Nat.mem_primesLE.mpr ⟨lower.trans small, prime⟩⟩, divides⟩

theorem centered_packet {k b c : ℕ} (kb : k+1 < b) (bc : b < c) (t : ℕ) (short : t<k) :
    ∃ q ∈ centerPrimes k b c, t ≡ centerResidue k b c q [MOD q] := by
  let m := k/2
  by_cases rightOne : t=m
  · refine ⟨b, by simp [centerPrimes], ?_⟩
    change t % b = centerResidue k b c b % b
    have center : centerResidue k b c b = k/2 := by simp [centerResidue]
    rw [center, rightOne]
  by_cases leftOne : t+1=m
  · have value : t=k/2-1 := by dsimp [m] at leftOne; omega
    refine ⟨c, by simp [centerPrimes], ?_⟩
    change t % c = centerResidue k b c c % c
    have center : centerResidue k b c c = k/2-1 := by simp [centerResidue, ne_of_gt bc]
    rw [center, value]
  have obtainPrime : ∃ q ∈ centerSmall k, 2*t+1 ≡ 2*m [MOD q] := by
    by_cases high : m ≤ t
    · let d := 2*(t-m)+1
      obtain ⟨q,hq,div⟩ := divisor_in_center (k := k) (n := d)
        (by dsimp [d]; omega) (by dsimp [d,m]; omega) (by dsimp [d]; omega)
      have eq : 2*t+1=2*m+d := by dsimp [d]; omega
      refine ⟨q,hq,?_⟩
      rw [eq]
      simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr div).add_left (2*m)
    · let d := 2*(m-t)-1
      obtain ⟨q,hq,div⟩ := divisor_in_center (k := k) (n := d)
        (by dsimp [d]; omega) (by dsimp [d,m]; omega) (by dsimp [d]; omega)
      have eq : 2*m=(2*t+1)+d := by dsimp [d]; omega
      refine ⟨q,hq,?_⟩
      rw [eq]
      simpa only [Nat.add_zero] using ((Nat.modEq_zero_iff_dvd.mpr div).add_left (2*t+1)).symm
  obtain ⟨q,hq,hits⟩ := obtainPrime
  obtain ⟨odd,hp⟩ := Finset.mem_erase.mp hq
  obtain ⟨small,prime⟩ := Nat.mem_primesLE.mp hp
  have qodd := prime.eq_two_or_odd.resolve_left odd
  have identity : 2*(m+(q-1)/2)+1=2*m+q := by omega
  have target : 2*(m+(q-1)/2)+1 ≡ 2*m [MOD q] := by
    rw [identity]
    simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_rfl : q ∣ q)).add_left (2*m)
  have cop := (Nat.coprime_primes prime Nat.prime_two).mpr odd
  refine ⟨q, by simp [centerPrimes, hq], ?_⟩
  simpa [centerResidue, m, show q ≠ b by omega, show q ≠ c by omega] using
    Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one (Nat.ModEq.add_right_cancel' 1 (hits.trans target.symm))

theorem next_prime_bound_centered {x z p k : ℕ} (positive : 0 < k) (old : 4*(k+1) ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q=p)
    (gap : Erdos687.Y z+1 < (2*p)*(k+1)) :
    Erdos687.Y x < 2*(Erdos687.Y z+1)+(2*p)*(8*(k+1)^2*4^(k+1)) := by
  obtain ⟨b, bp, kb, blimit⟩ := Nat.exists_prime_lt_and_le_two_mul (k+1) (by omega)
  obtain ⟨c, cp, bc, climit⟩ := Nat.exists_prime_lt_and_le_two_mul b bp.ne_zero
  have cz : c ≤ z := by omega
  have fact (q : ℕ) (hq : q ∈ centerPrimes k b c) : q ≤ z ∧ q.Prime ∧ q ≠ 2 := by
    rcases Finset.mem_insert.mp hq with rfl | tail
    · exact ⟨by omega,bp,by omega⟩
    rcases Finset.mem_insert.mp tail with rfl | hsmall
    · exact ⟨cz,cp,by omega⟩
    obtain ⟨odd,h⟩ := Finset.mem_erase.mp hsmall
    obtain ⟨bound, pr⟩ := Nat.mem_primesLE.mp h
    exact ⟨by omega, pr, odd⟩
  have cop : (∏ q ∈ centerPrimes k b c, q).Coprime (2*p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    obtain ⟨small, pr, odd⟩ := fact q hq
    exact ((Nat.coprime_primes pr Nat.prime_two).mpr odd).mul_right
      ((Nat.coprime_primes pr prime).mpr (by omega))
  have result := next_prime_bound_of_packet (show 2 ≤ z by omega) zp prime only
    (fun q hq => (fact q hq).1) (fun q hq => (fact q hq).2.1) cop
    (centerResidue k b c) (centered_packet kb bc) gap
  have higher (v : ℕ) (kv : k+1<v) : v ∉ centerSmall k :=
    fun h => (not_le_of_gt kv) (Nat.le_of_mem_primesLE (Finset.mem_erase.mp h).2)
  have notc := higher c (by omega)
  have notb : b ∉ insert c (centerSmall k) := by simp [ne_of_lt bc, higher b kb]
  have product : (∏ q ∈ centerSmall k, q) ≤ primorial (k+1) := by
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 2 _)
    intro q hq _
    exact (Nat.prime_of_mem_primesLE hq).one_le
  have period : (∏ q ∈ centerPrimes k b c, q) ≤ 8*(k+1)^2*4^(k+1) := by
    rw [centerPrimes, Finset.prod_insert notb, Finset.prod_insert notc, ← Nat.mul_assoc]
    have factor := Nat.mul_le_mul blimit (show c ≤ 4*(k+1) by omega)
    have bound := Nat.mul_le_mul factor (product.trans (primorial_le_four_pow _))
    convert bound using 1
    ring
  have upper : (∏ q ∈ centerPrimes k b c, q)-k-1 ≤ 8*(k+1)^2*4^(k+1) := by omega
  exact result.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left (2*p) upper) _)

#print axioms centered_packet
#print axioms next_prime_bound_centered

end Fleet687.Progression
