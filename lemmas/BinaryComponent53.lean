import Init

/-! The binary component cannot be supported just on 5 and 53 once its exponent exceeds two. -/
namespace BinaryComponent53

private theorem binary_residue (k : Nat) :
    2 ^ (k + 3) % 24 = 8 ∨ 2 ^ (k + 3) % 24 = 16 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem odd_residue (u : Nat) : 53 ^ u % 24 = 1 ∨ 53 ^ u % 24 = 5 := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- The complete set of solutions to the two-prime binary-component equation. -/
theorem equation_iff (a u : Nat) : 2 ^ a + 1 = 5 * 53 ^ u ↔ a = 2 ∧ u = 0 := by
  constructor
  · intro h
    have bound : a < 3 := by
      by_cases small : a < 3
      · exact small
      exfalso
      have he : a = (a - 3) + 3 := by omega
      have l := binary_residue (a-3)
      rw [← he] at l
      have both := congrArg (fun z => z % 24) h
      change (2^a+1)%24 = (5*53^u)%24 at both
      rw [← Nat.mod_add_mod _ 24 1, Nat.mul_mod] at both
      rcases l with l | l <;> rcases odd_residue u with r | r <;>
        rw [l, r] at both <;> contradiction
    have hu : u = 0 := by
      cases u with
      | zero => rfl
      | succ u =>
        have pos := Nat.pow_pos (n := u) (by decide : 0 < 53)
        rw [Nat.pow_succ] at h
        have small : 2^a ≤ 4 := by
          have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
          rcases cases with h | h | h <;> rw [h] <;> decide
        omega
    subst u
    refine ⟨?_, rfl⟩
    have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases cases with ha | ha | ha
    · subst a; contradiction
    · subst a; contradiction
    · exact ha
  · rintro ⟨rfl, rfl⟩
    decide

end BinaryComponent53
