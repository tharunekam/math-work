import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Oeis67599.CompositeCube

abbrev Residue := ZMod 60427

private theorem small_indices : ∀ i : Fin 32, (10 : Residue) ^ i.val ≠ 36518 := by
  decide +kernel

private theorem third_roots (L : ℕ) (hx : (10 : Residue)^L = 36518) : L % 3 = 2 := by
  have hbase : (10 : Residue)^10071 = 59355 := by decide +kernel
  have hvalue : (36518 : Residue)^10071 = 1071 := by decide +kernel
  have hcycle : (59355 : Residue)^3 = 1 := by decide +kernel
  have hpow : (59355 : Residue)^L = 1071 := calc
    (59355 : Residue)^L = ((10 : Residue)^10071)^L := by rw [hbase]
    _ = ((10 : Residue)^L)^10071 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = 1071 := by rw [hx, hvalue]
  have heq : (59355 : Residue)^(L % 3) = 1071 := by
    calc
      (59355 : Residue)^(L % 3) = (59355^3)^(L/3) * 59355^(L%3) := by
        rw [hcycle, one_pow, one_mul]
      _ = 59355^L := by rw [← pow_mul, ← pow_add, show 3*(L/3)+L%3 = L by omega]
      _ = 1071 := hpow
  have hrem := Nat.mod_lt L (by decide : 0 < 3)
  rcases (show L%3 = 0 ∨ L%3 = 1 ∨ L%3 = 2 by omega) with h | h | h
  · rw [h, pow_zero] at heq
    exact False.elim ((by decide : (1 : Residue) ≠ 1071) heq)
  · rw [h, pow_one] at heq
    exact False.elim ((by decide : (59355 : Residue) ≠ 1071) heq)
  · exact h

theorem cube_quotient_not_prime (d q x : ℕ) (hd : 0 < d) (hx : d < x)
    (h : d*q = x^3+1) : ¬ q.Prime := by
  intro hq
  cases x with
  | zero => omega
  | succ y =>
    have hf : d*q = (y+2)*(y*y+y+1) := by rw [h]; simp only [Nat.succ_eq_add_one]; ring
    have ha : d < y+2 := by omega
    have hb : d < y*y+y+1 := by nlinarith [Nat.zero_le (y*y)]
    have hp : q ∣ (y+2)*(y*y+y+1) := by
      rw [← hf]
      exact ⟨d,Nat.mul_comm d q⟩
    rcases hq.dvd_mul.mp hp with hleft | hright
    · have hle := Nat.le_of_dvd (show 0 < y+2 by omega) hleft
      have h₁ := Nat.mul_le_mul_left d hle
      have h₂ := Nat.mul_lt_mul_of_pos_left hb (show 0 < y+2 by omega)
      nlinarith only [hf, h₁, h₂]
    · have hle := Nat.le_of_dvd (show 0 < y*y+y+1 by omega) hright
      have h₁ := Nat.mul_le_mul_left d hle
      have h₂ := Nat.mul_lt_mul_of_pos_right ha (show 0 < y*y+y+1 by omega)
      nlinarith only [hf, h₁, h₂]

/-- No terminal prime gives a fixed point with cofactor 578125288536233. -/
theorem no_prime_for_cofactor (q L : ℕ)
    (he : 578125288536223*q = 234206590631310*10^L+1) : ¬ q.Prime := by
  have hm := congrArg (fun n : ℕ => (n : Residue)) he
  push_cast at hm
  have hd : (578125288536223 : Residue) = 0 := by decide +kernel
  rw [hd, zero_mul] at hm
  have ha : (234206590631310 : Residue)*10^L = -1 := by
    calc
      (234206590631310 : Residue)*10^L = 234206590631310*10^L+1-1 := by ring
      _ = -1 := by rw [← hm]; ring
  have hmul : (23909 : Residue)*234206590631310 = 1 := by decide +kernel
  have hn : (23909 : Residue)*(-1) = 36518 := by decide +kernel
  have hx : (10 : Residue)^L = 36518 := by
    calc
      (10 : Residue)^L = 23909*(234206590631310*10^L) := by rw [← mul_assoc, hmul, one_mul]
      _ = 36518 := by rw [ha, hn]
  have hr := third_roots L hx
  have hlo : 32 ≤ L := by
    by_contra hc
    exact small_indices ⟨L, by omega⟩ hx
  let j := L/3+1
  have hj : L+1 = j*3 := by dsimp [j]; omega
  have hjlo : 11 ≤ j := by dsimp [j]; omega
  have hten : (10:ℕ)^11 ≤ 10^j := Nat.pow_le_pow_right (by decide) hjlo
  have hlarge : 578125288536223 < 28611*10^j := by
    have hbound := Nat.mul_le_mul_left 28611 hten
    norm_num at hbound
    omega
  apply cube_quotient_not_prime 578125288536223 q (28611*10^j) (by decide) hlarge
  calc
    578125288536223*q = 234206590631310*10^L+1 := he
    _ = 23420659063131*10^(L+1)+1 := by rw [pow_succ]; ring
    _ = (28611*10^j)^3+1 := by rw [hj, pow_mul]; ring

end Oeis67599.CompositeCube
