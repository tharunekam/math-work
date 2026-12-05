import Unitary53TerminalLedger

/-! A finite rectangular count gives a lower bound for an actual prime divisor.
All numerical comparisons in the application use small fixed integer powers. -/
namespace Unitary53TerminalCount

open scoped BigOperators
open Unitary53TerminalPaths (ordinary terminals potential weight)

private def coordinates (p : ℕ) : ℕ × ℕ := ((p+1).factorization 2, weight p)

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
  (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

include h unique in
/-- A rectangular bound on the two exponents at the terminal primes. -/
theorem rectangle {P U V : ℕ} (bound : ∀ p ∈ ordinary n, p ≤ P)
    (two : P+1 ≤ 2^U) (fifty : Nat.log 53 (P+1) ≤ V)
    (apos : 0 < padicValNat 2 n) :
    n.factorization 53 ≤ 1+V+(U+1)*(V+1)*V := by
  classical
  have prime53 : Nat.Prime 53 := by decide
  have wt (p : ℕ) : weight p ≤ potential p := by
    unfold weight potential
    rw [Nat.factorization_def _ prime53]
    exact padicValNat_le_nat_log _
  have pot (p : ℕ) (hp : p ∈ terminals n) : potential p ≤ Nat.log 53 (P+1) :=
    Nat.log_mono_right (Nat.succ_le_succ (bound p (Finset.mem_filter.mp hp).1))
  let B := (Finset.range (U+1)).product (Finset.range (V+1))
  have inside (p : ℕ) (hp : p ∈ terminals n) : coordinates p ∈ B := by
    have b2 : (p+1).factorization 2 ≤ U := by
      rw [Nat.factorization_def _ Nat.prime_two]
      calc padicValNat 2 (p+1) ≤ Nat.log 2 (p+1) := padicValNat_le_nat_log _
           _ ≤ Nat.log 2 (2^U) := Nat.log_mono_right
             ((Nat.succ_le_succ (bound p (Finset.mem_filter.mp hp).1)).trans two)
           _ = U := Nat.log_pow (by decide) _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le b2),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((wt p).trans ((pot p hp).trans fifty)))⟩
  have injective : Set.InjOn coordinates (↑(terminals n) : Set ℕ) := by
    intro p hp r hr eq
    have eu := congrArg Prod.fst eq
    have ev := congrArg Prod.snd eq
    change (p+1).factorization 2 = (r+1).factorization 2 at eu
    change weight p = weight r at ev
    have pform := Unitary53TerminalPaths.terminal_form h unique hp
    have rform := Unitary53TerminalPaths.terminal_form h unique hr
    rw [eu, ev] at pform
    exact Nat.succ.inj (pform.trans rform.symm)
  have count : (terminals n).card ≤ (U+1)*(V+1) := by
    calc (terminals n).card ≤ B.card := Finset.card_le_card_of_injOn coordinates inside injective
         _ = _ := by simp [B, Finset.card_product]
  have costs : (∑ p ∈ terminals n, (Nat.log 53 (P+1)-potential p+weight p)) ≤
      (terminals n).card*V := by
    calc _ ≤ ∑ _p ∈ terminals n, V := by
           apply Finset.sum_le_sum
           intro p hp
           have := wt p
           have := pot p hp
           omega
         _ = _ := by simp [nsmul_eq_mul]
  have sumBound := costs.trans (Nat.mul_le_mul_right V count)
  have all := Unitary53TerminalLedger.total_capacity h unique bound apos
  omega

include h unique in
/-- At either residual exponent level the integer has an ordinary prime factor
at least 2^206. This uses only the rectangle bound and exact integer arithmetic. -/
theorem large_prime (apos : 0 < padicValNat 2 n) (heavy : 262144 ≤ n.factorization 53) :
    ∃ p ∈ ordinary n, 2^206 ≤ p := by
  by_contra! small
  let P : ℕ := 2^206-1
  have top : P+1 = 2^206 := by
    change (2:ℕ)^206-1+1 = 2^206
    decide +kernel
  have bound (p : ℕ) (hp : p ∈ ordinary n) : p ≤ P := by
    have lt := small p hp
    dsimp [P]
    omega
  have logCap : Nat.log 53 (P+1) ≤ 35 := by
    have lt : Nat.log 53 (P+1) < 36 := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _)
      (by rw [top]; decide +kernel)
    omega
  have lim := rectangle h unique bound (U := 206) top.le logCap apos
  omega

include h unique in
/-- In the two surviving dyadic branches this conclusion is independent of the
other restrictions on the binary exponent and the excluded higher levels. -/
theorem residual_large_prime
    (residual : n.factorization 53 % 524288 = 262144 ∨ 16777216 ∣ n.factorization 53)
    (binary : padicValNat 2 n % 4 = 2) :
    ∃ p ∈ ordinary n, 2^206 ≤ p := by
  have prime53 : Nat.Prime 53 := by decide
  have square := ((unique 53).mpr rfl).2.2
  have twice := (prime53.pow_dvd_iff_le_factorization h.2.ne').mp square
  apply large_prime h unique (by omega)
  rcases residual with rem | dv
  · have low := Nat.mod_le (n.factorization 53) 524288
    omega
  · have low := Nat.le_of_dvd (show 0 < n.factorization 53 by omega) dv
    omega

end Unitary53TerminalCount
