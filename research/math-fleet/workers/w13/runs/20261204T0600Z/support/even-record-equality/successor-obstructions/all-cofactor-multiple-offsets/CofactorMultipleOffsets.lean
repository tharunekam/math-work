import Mathlib

namespace W13.CofactorMultipleOffsets

theorem strict_predecessor (tau : ℕ → ℕ) (B p T C d : ℕ)
    (hd : 0 < d) (hdB : d < B) (hp : C < p)
    (hmul : tau (p * (B - d)) ≤ 2 * tau (B - d))
    (hcap : 2 * tau (B - d) < T + (C + 1) * d) :
    p * (B - d) + tau (p * (B - d)) < p * B + T := by
  have hsplit : p * (B - d) + p * d = p * B := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hdB)]
  have hCp : C + 1 ≤ p := by omega
  have hlt : (C + 1) * d ≤ p * d := Nat.mul_le_mul_right d hCp
  omega

theorem no_successor_multiple (B p T d : ℕ)
    (hd : 1 ≤ d) (hp : T - 2 ≤ p) :
    p * B + (T - 2) ≤ p * (B + d) := by
  rw [Nat.mul_add]
  have h : p * 1 ≤ p * d := Nat.mul_le_mul_left p hd
  omega

theorem cutoff_safe (tau : ℕ → ℕ) (B T C M d : ℕ)
    (hM : tau (B - d) ≤ M)
    (hcut : 2 * M < T + (C + 1) * d) :
    2 * tau (B - d) < T + (C + 1) * d := by
  omega

#print axioms strict_predecessor
#print axioms no_successor_multiple
#print axioms cutoff_safe

end W13.CofactorMultipleOffsets
