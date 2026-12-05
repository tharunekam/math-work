import ModularGapFibers
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace A154258.ModularGap.Arithmetic

open Nat

theorem fib_square_lt_three_pow : ∀ n : ℕ, fib n ^ 2 < 3^n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n+3 => by
    have hle : fib (n+3) ≤ 3*fib (n+1) := by
      have h := Nat.fib_le_fib_succ (n:=n)
      have h2 : fib (n+2) = fib n + fib (n+1) := Nat.fib_add_two
      have h3 : fib (n+3) = fib (n+1) + fib (n+2) := Nat.fib_add_two
      omega
    calc
      fib (n+3)^2 ≤ (3*fib (n+1))^2 := Nat.pow_le_pow_left hle 2
      _ = 9*fib (n+1)^2 := by ring
      _ < 9*3^(n+1) := Nat.mul_lt_mul_of_pos_left (fib_square_lt_three_pow (n+1)) (by decide)
      _ = 3^(n+3) := by rw [show n+3=(n+1)+2 by omega, pow_add]; ring

theorem power_factor_count_le {M b : ℕ} (hM : 0 < M)
    (hs : ∀ q ∈ M.primeFactors, b ≤ q) : b ^ M.primeFactors.card ≤ M := by
  calc
    b ^ M.primeFactors.card = ∏ _q ∈ M.primeFactors, b := by simp
    _ ≤ ∏ q ∈ M.primeFactors, q := Finset.prod_le_prod' hs
    _ ≤ M := Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)

theorem prime_block_long_enough {l : ℕ} (hl : l.Prime) (hsix : 6 < l) :
    2 * (fib l).primeFactors.card + 1 ≤ l := by
  have hm : 0 < fib l := Nat.fib_pos.mpr (by omega)
  have low (q : ℕ) (hq : q ∈ (fib l).primeFactors) : 3 ≤ q := by
    obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hq
    have hq2 := hprime.two_le
    by_contra hn
    have he : q=2 := by omega
    subst q
    have hd := prime_index_dvd_of_common_zero Nat.prime_two hl hdvd (by decide : 2 ∣ fib 3)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have hpow := Nat.pow_le_pow_left (power_factor_count_le hm low) 2
  have hless := fib_square_lt_three_pow l
  by_contra hn
  have hle : l ≤ (fib l).primeFactors.card * 2 := by omega
  have rev := Nat.pow_le_pow_right (by decide : 0 < 3) hle
  rw [pow_mul] at rev
  omega

theorem double_prime_block_long_enough {l : ℕ} (hl : l.Prime) (hsix : 6 < l) :
    2 * (fib (2*l)).primeFactors.card + 1 ≤ l := by
  have hm : 0 < fib (2*l) := Nat.fib_pos.mpr (by omega)
  have low (q : ℕ) (hq : q ∈ (fib (2*l)).primeFactors) : 9 ≤ q := by
    obtain ⟨hp,hdvd,_⟩ := Nat.mem_primeFactors.mp hq
    by_contra hn
    have ht : q < 9 := by omega
    have tab : ∀ i : Fin 9, Nat.Prime i.val → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 := by decide
    have hc := tab ⟨q,ht⟩ hp
    change q=2 ∨ q=3 ∨ q=5 ∨ q=7 at hc
    rcases hc with rfl | rfl | rfl | rfl
    · have hd := double_prime_index_dvd_of_common_zero hp hl hdvd (by decide : 2 ∣ fib 3)
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      omega
    · have hd := double_prime_index_dvd_of_common_zero hp hl hdvd (by decide : 3 ∣ fib 4)
      have := Nat.le_of_dvd (by decide : 0 < 4) hd
      omega
    · have hd := double_prime_index_dvd_of_common_zero hp hl hdvd (by decide : 5 ∣ fib 5)
      have := Nat.le_of_dvd (by decide : 0 < 5) hd
      omega
    · have hd := double_prime_index_dvd_of_common_zero hp hl hdvd (by decide : 7 ∣ fib 8)
      have h8 : l ∣ 2^3 := hd
      have := Nat.le_of_dvd (by decide : 0 < 2) (hl.dvd_of_dvd_pow h8)
      omega
  have hpow := power_factor_count_le hm low
  have hless := fib_square_lt_three_pow (2*l)
  rw [Nat.mul_comm 2 l, pow_mul] at hless
  have hsmall : fib (2*l) < 3^l := by
    by_contra hh
    have hh' : 3^l ≤ fib (2*l) := by omega
    have hsq := Nat.pow_le_pow_left hh' 2
    rw [Nat.mul_comm 2 l] at hsq
    omega
  by_contra hn
  have hle : l ≤ 2 * (fib (2*l)).primeFactors.card := by omega
  have rev := Nat.pow_le_pow_right (by decide : 0 < 3) hle
  rw [pow_mul] at rev
  change 3^l ≤ 9^(fib (2*l)).primeFactors.card at rev
  omega

#print axioms fib_square_lt_three_pow
#print axioms power_factor_count_le
#print axioms prime_block_long_enough
#print axioms double_prime_block_long_enough

end A154258.ModularGap.Arithmetic
