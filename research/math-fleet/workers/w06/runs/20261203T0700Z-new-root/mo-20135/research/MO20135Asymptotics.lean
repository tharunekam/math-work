import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter

namespace OMA.S_mo_20135

/-- The ordered-tuple count supplies a lower bound for the number of subsets. -/
private theorem pow_le_choose_of_room (N k b : ℕ) (room : (b + 1) * k ≤ N) :
    b ^ k ≤ N.choose k := by
  have h : b * k ≤ N + 1 - k := by
    rw [Nat.add_mul, Nat.one_mul] at room
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  calc
    b ^ k * k.factorial ≤ b ^ k * k ^ k := Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)
    _ = (b * k) ^ k := (Nat.mul_pow _ _ _).symm
    _ ≤ (N + 1 - k) ^ k := Nat.pow_le_pow_left h k
    _ ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
    _ = N.choose k * k.factorial := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]

/-- At any prescribed exponent, a fixed linear number of graph edges suffices. -/
theorem eventually_many_graphs (t : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, 2 * n ^ (t * n) ≤ (n.choose 2).choose (d * n) := by
  let d := 2 * (t + 1)
  refine ⟨d, by dsimp [d]; omega, eventually_atTop.2 ⟨(8*d+8)^2, ?_⟩⟩
  intro n hn
  let s := n.sqrt
  have hs : 8*d + 8 ≤ s := Nat.le_sqrt'.2 hn
  have hsq : s * s ≤ n := Nat.sqrt_le _
  have hn' : 2 ≤ n := by nlinarith
  have hpair : 2*d*(s+2) ≤ n-1 := by
    have h := Nat.mul_le_mul_right s (show 2*d + 4 ≤ s by omega)
    have hgap : 2*d*(s+2) + 1 ≤ n := by nlinarith
    omega
  have room : ((s+1)+1) * (d*n) ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    calc
      (s+1+1) * (d*n) * 2 = n * (2*d*(s+2)) := by ring
      _ ≤ n * (n-1) := Nat.mul_le_mul_left n hpair
  have hbase : n ≤ (s+1)^2 := (Nat.lt_succ_sqrt' _).le
  have hextra : 2 ≤ n^n := by
    calc
      2 ≤ n := hn'
      _ = n^1 := (pow_one _).symm
      _ ≤ n^n := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    2 * n^(t*n) ≤ n^n * n^(t*n) := Nat.mul_le_mul_right _ hextra
    _ = n^((t+1)*n) := by rw [← pow_add]; congr 1; ring
    _ ≤ ((s+1)^2)^((t+1)*n) := Nat.pow_le_pow_left hbase _
    _ = (s+1)^(d*n) := by rw [← pow_mul]; congr 1; dsimp [d]; ring
    _ ≤ (n.choose 2).choose (d*n) := pow_le_choose_of_room _ _ _ room

end OMA.S_mo_20135
