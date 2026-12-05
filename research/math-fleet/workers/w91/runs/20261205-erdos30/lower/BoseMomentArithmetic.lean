import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace W91.BoseMomentArithmetic

/-- Put q=b+1. Below total degree 3(q−1) the only positive multiplicative
period reachable by choosing exponents 1 and q is q²−1. It requires
exactly q−1 choices of each exponent. -/
theorem unique_positive_period (b j k : ℕ) (hb : 0<b) (hsize : j+k < 3*b)
    (hpos : 0 < j+(b+1)*k) (hdiv : b*(b+2) ∣ j+(b+1)*k) :
    j=b ∧ k=b := by
  obtain ⟨u,hu⟩ := hdiv
  have hm : 0 < b*(b+2) := Nat.mul_pos hb (by omega)
  have hlt : j+(b+1)*k < 3*(b*(b+2)) := by
    calc
      _ ≤ (b+1)*(j+k) := by nlinarith [Nat.zero_le (b*j)]
      _ < (b+1)*(3*b) := Nat.mul_lt_mul_of_pos_left hsize (by omega)
      _ ≤ _ := by nlinarith
  have hu3 : u < 3 := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_left (b*(b+2)) hh
    nlinarith
  have hne : u ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hu
    omega
  have htwo : u ≠ 2 := by
    intro h
    rw [h] at hu
    have hk : k ≤ 2*b+1 := by
      by_contra! hk
      have he : 2*(b+1) ≤ k := by omega
      have hmul := Nat.mul_le_mul_left (b+1) he
      nlinarith
    have hp := Nat.mul_le_mul_left b hk
    nlinarith
  have hu1 : u=1 := by omega
  rw [hu1, Nat.mul_one] at hu
  have hub : k ≤ b := by
    by_contra! h
    have he : b+1 ≤ k := by omega
    have hmul := Nat.mul_le_mul_left (b+1) he
    nlinarith
  have hlb : b ≤ k := by
    by_contra! h
    have he : k+1 ≤ b := by omega
    have hmul := Nat.mul_le_mul_left b he
    nlinarith
  have hk : k=b := by omega
  subst k
  exact ⟨by nlinarith, rfl⟩

end W91.BoseMomentArithmetic
