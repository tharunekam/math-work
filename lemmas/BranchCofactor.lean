import UnarySupplierPath

/-! A branching vertex has value `2^(g+1) * P - 1`, where P is the
product of its odd children. Each ancestor up to the endpoint has a
single ordinary child. The list includes the initial branching step. -/

namespace BranchCofactor

open UnarySupplierPath

/-- Dropping the low bits of the endpoint recovers the complete product
of the children, regardless of how the remaining width is split. -/
theorem recover_product (g : Nat) (rest : List Nat) (P : Nat) (hP : 0 < P) :
    advance P (g :: rest) / 2 ^ width (g :: rest) + 1 = P := by
  have lo := path_lower (g :: rest) P hP
  have eqn := cancel (g :: rest) P hP
  have pos : 0 < offsets (g :: rest) := by
    change 0 < 2 ^ width rest + offsets rest
    have := Nat.two_pow_pos (width rest)
    omega
  have restore : P - 1 + 1 = P := by omega
  have round : advance P (g :: rest) / 2 ^ width (g :: rest) = P - 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      exact Nat.le_of_lt lo
    · rw [restore, Nat.mul_comm P]
      omega
  omega

/-- The quotient's successor is divisible by d precisely on the last
block of s residues modulo d*s. -/
theorem residue_test (E s d : Nat) (hs : 0 < s) (hd : 0 < d) :
    d ∣ E / s + 1 ↔ (d - 1) * s ≤ E % (d * s) := by
  rw [← Nat.le_div_iff_mul_le hs, Nat.mod_mul_left_div_self]
  cases d with
  | zero => omega
  | succ k =>
    rw [Nat.dvd_iff_mod_eq_zero, Nat.succ_mod_succ_eq_zero_iff]
    change (E / s) % (k + 1) = k ↔ k ≤ (E / s) % (k + 1)
    have limit : (E / s) % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
    omega

/-- This test takes only the observed endpoint, total width and proposed
factor. It applies to a product of any number of odd children. -/
theorem child_factor_iff (g : Nat) (rest : List Nat) (P d : Nat)
    (hP : 0 < P) (hd : 0 < d) :
    d ∣ P ↔ (d - 1) * 2 ^ width (g :: rest) ≤
      advance P (g :: rest) % (d * 2 ^ width (g :: rest)) := by
  have test := residue_test (advance P (g :: rest)) (2 ^ width (g :: rest)) d
    (Nat.two_pow_pos _) hd
  rw [recover_product g rest P hP] at test
  exact test

/-- Two nontrivial child factors give a proper divisor of the recovered
integer. In particular, a prime recovered value rules out a split. -/
theorem proper_factor_of_split (g : Nat) (rest : List Nat) (a b : Nat)
    (ha : 1 < a) (hb : 1 < b) :
    let Q := advance (a * b) (g :: rest) / 2 ^ width (g :: rest) + 1
    a ∣ Q ∧ 1 < a ∧ a < Q := by
  dsimp only
  rw [recover_product g rest (a * b) (Nat.mul_pos (by omega) (by omega))]
  refine ⟨Nat.dvd_mul_right a b, ha, ?_⟩
  calc
    a = a * 1 := (Nat.mul_one _).symm
    _ < a * b := Nat.mul_lt_mul_of_pos_left hb (by omega)

/-- In the first level-18 support alternative, 26407 + 1 = 8 * 3301
and 3301 + 1 = 2 * 13 * 127. The factor 7 occurs below 13 and fails
the direct-child test at the split. -/
theorem level18_split :
    advance (13 * 127) [0, 2] = 26407 ∧
    width [0, 2] = 4 ∧
    26407 / 16 + 1 = 13 * 127 ∧
    (13 - 1) * 16 ≤ 26407 % (13 * 16) ∧
    (127 - 1) * 16 ≤ 26407 % (127 * 16) ∧
    26407 % (7 * 16) < (7 - 1) * 16 := by decide

/-- In this support, the two proposed coprime children force the total
width even when the unary jump sizes are unknown. -/
theorem level18_forced_width (w : Nat) (h : 1651 ∣ 26407 / 2 ^ w + 1) :
    w = 4 := by
  by_cases small : w < 5
  · have finite : ∀ i : Fin 5, 1651 ∣ 26407 / 2 ^ (i : Nat) + 1 → (i : Nat) = 4 := by
      decide
    exact finite ⟨w, small⟩ h
  · have scale : (2 : Nat)^5 ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
    have bound := Nat.mul_le_mul_left 1650 scale
    have upper : 26407 / 2^w < 1650 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).2 (by omega)
    have lower := Nat.le_of_dvd (Nat.succ_pos _) h
    omega

end BranchCofactor
