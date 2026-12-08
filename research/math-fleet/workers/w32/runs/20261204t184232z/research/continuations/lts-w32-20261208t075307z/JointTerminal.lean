import Mathlib

/- Research-only elementary interfaces, not a root proof. -/
namespace Fleet661

theorem joint_terminal_norm_gap (R : ℝ) (ax ay bx byCoord : ℝ)
    (hA : ax ^ 2 + ay ^ 2 ≤ R) (hB : bx ^ 2 + byCoord ^ 2 ≤ R) :
    (ax - bx) ^ 2 + (ay - byCoord) ^ 2 ≤ 4 * R := by
  nlinarith [sq_nonneg (ax + bx), sq_nonneg (ay + byCoord)]

theorem joint_terminal_modulus_excludes (M v R : ℕ) (hv : 0 < v)
    (hdiv : M ∣ v) (hsize : v ≤ 4 * R) (hgap : 4 * R < M) : False := by
  have hle : M ≤ v := Nat.le_of_dvd hv hdiv
  omega

theorem joint_terminal_palette_budget (m n bad K r C : ℕ)
    (hpin : m * n ≤ 2 * r * m * K + bad) (hbad : bad ≤ n * C) :
    m * n ≤ 2 * r * m * K + n * C := by omega

theorem joint_terminal_balanced_cancel (n K C : ℕ) (hn : 0 < n)
    (h : n * n ≤ 2 * 1 * n * K + n * C) : n ≤ 2 * K + C := by
  have ht : n * n ≤ n * (2 * K + C) := by
    calc
      n * n ≤ 2 * 1 * n * K + n * C := h
      _ = n * (2 * K + C) := by ring
  by_contra hh
  have hlt : 2 * K + C < n := by omega
  have := Nat.mul_lt_mul_of_pos_left hlt hn
  omega

end Fleet661
