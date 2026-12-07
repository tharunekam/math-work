import Mathlib
namespace W9061581

theorem fullLiftGap
    (R m d c C x : ℕ) (hodd : R % 2 = 1) (hmR : R ≤ m)
    (hdR : d < R) (hc : 0 < c) (hcd : c < d)
    (hf : 2 * C = (m - 1) * d + 2 * c)
    (heq : m * R = 2 ^ (x + 1) * C + 1) : False := by
  have hb : 0 < (2 : ℕ) ^ x := pow_pos (by decide) _
  have hne : (2 : ℕ) ^ x * d ≠ R := by
    cases x with
    | zero => simpa using (Nat.ne_of_lt hdR)
    | succ j =>
      intro h
      have hr : R = 2 * (2 ^ j * d) := by
        rw [← h, pow_succ]
        ring
      omega
  cases m with
  | zero => omega
  | succ k =>
    change 2 * C = k * d + 2 * c at hf
    have hRk : R ≤ k + 1 := hmR
    have H : (k + 1) * R = k * (2 ^ x * d) + 2 * (2 ^ x * c) + 1 := by
      calc
        (k + 1) * R = 2 ^ (x + 1) * C + 1 := heq
        _ = 2 ^ x * (2 * C) + 1 := by rw [pow_succ]; ring
        _ = k * (2 ^ x * d) + 2 * (2 ^ x * c) + 1 := by rw [hf]; ring
    by_cases small : 2 ^ x * d < R
    · have h1 := Nat.mul_le_mul_left (k+1) (show 2 ^ x * d + 1 ≤ R by omega)
      have h2 := Nat.mul_le_mul_left (2^x) (show c + 1 ≤ d by omega)
      nlinarith only [H, h1, h2, small, hRk, hb]
    · have large : R + 1 ≤ 2 ^ x * d := by omega
      have h1 := Nat.mul_le_mul_left k large
      have h2 : 0 < 2 ^ x * c := Nat.mul_pos hb hc
      nlinarith only [H, h1, h2, hRk]

theorem oddFullLiftImpossible
    (R m d c C x : ℕ) (hodd : R % 2 = 1) (hmR : R ≤ m)
    (hdR : d < R) (hc : 0 < c) (hcd : c < d) (hx : 0 < x)
    (hf : 2 * C = (m - 1) * d + 2 * c)
    (heq : m * R - 1 = 2 ^ x * C) : False := by
  cases x with
  | zero => omega
  | succ j =>
    apply fullLiftGap R m d c C j hodd hmR hdR hc hcd hf
    have hpos : 0 < m * R := Nat.mul_pos (by omega) (by omega)
    omega

end W9061581

#print axioms W9061581.fullLiftGap
#print axioms W9061581.oddFullLiftImpossible
