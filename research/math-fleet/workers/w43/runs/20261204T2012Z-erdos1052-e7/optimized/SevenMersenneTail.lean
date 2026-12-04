import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
A sharper bound for prime Mersenne roots. The finite-set induction follows
`tail_bound` in accepted reduction R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1,
immutable upstream base 7513dc620b7c12c4237e7809dc2369311ee17733.
The new hypothesis requires successive roots to grow by at least 4q+3.
-/

open scoped BigOperators
namespace SevenMersenneTail

theorem mersenne_exponent_odd {q k : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hk : q + 1 = 2 ^ k) : k % 2 = 1 := by
  by_contra hodd
  have heven : k % 2 = 0 := by omega
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero heven
  have hp : 2 ^ k % 3 = 1 := by
    rw [hj, pow_mul, Nat.pow_mod]
    norm_num
  have hthree : 3 ∣ q := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← hk] at hp
    omega
  exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hthree).symm

theorem mersenne_gap {q q' k k' : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (hq3 : q ≠ 3) (hq3' : q' ≠ 3)
    (hk : q + 1 = 2 ^ k) (hk' : q' + 1 = 2 ^ k') (hlt : q < q') :
    4 * q + 3 ≤ q' := by
  have hodd := mersenne_exponent_odd hq hq3 hk
  have hodd' := mersenne_exponent_odd hq' hq3' hk'
  have hkk : k < k' := by
    by_contra hge
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k' ≤ k)
    omega
  have hgap : k + 2 ≤ k' := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hgap
  rw [pow_add] at hp
  norm_num at hp
  omega

theorem quadruple_tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * q + 3 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (4 * q + 3) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((3 * (((4 * q + 3 : ℕ) : ℚ) + 1)) / (3 * ((4 * q + 3 : ℕ) : ℚ) - 5)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ (3 * ((q : ℚ) + 1)) / (3 * (q : ℚ) - 5) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_tail_bound (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (hge : ∀ q ∈ Q, a ≤ q) (hprime : ∀ q ∈ Q, q.Prime)
    (hthree : ∀ q ∈ Q, q ≠ 3)
    (hpower : ∀ q ∈ Q, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
  apply quadruple_tail_bound Q.card Q a rfl ha hge
  intro q hq q' hq' hlt
  obtain ⟨k, hk⟩ := hpower q hq
  obtain ⟨k', hk'⟩ := hpower q' hq'
  exact mersenne_gap (hprime q hq) (hprime q' hq')
    (hthree q hq) (hthree q' hq') hk hk' hlt


end SevenMersenneTail
#print axioms SevenMersenneTail.mersenne_tail_bound
