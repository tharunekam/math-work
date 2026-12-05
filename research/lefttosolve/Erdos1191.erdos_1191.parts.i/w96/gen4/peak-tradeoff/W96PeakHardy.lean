import Mathlib

/-! A fully discrete Hardy estimate for quadrupling cutoffs. -/

namespace W96PeakHardy

open Finset

/-- The geometrically weighted sum of the first k positive-index squares. -/
def mass (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4 * mass f k + f (k+1)^2

theorem mass_eq_sum (f : ℕ → ℕ) (k : ℕ) :
    mass f k = ∑ i ∈ range k, 4^(k-(i+1)) * f (i+1)^2 := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass, ih, mul_sum, sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    apply congrArg (· + f (k+1)^2)
    apply sum_congr rfl
    intro i hi
    have e : (k+1)-(i+1) = (k-(i+1))+1 := by
      have := mem_range.mp hi
      omega
    rw [e, pow_succ]
    ring

/-- Weighted Hardy inequality, including the spare endpoint needed to induct. -/
theorem hardy {b delta : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ k, b (k+1) = b k + delta (k+1)) (k : ℕ) :
    mass b k + b k ^ 2 ≤ 4 * mass delta k := by
  have convex (x y : ℕ) : 2 * (x+y)^2 ≤ 4*x^2 + 4*y^2 := by
    rcases le_total x y with h | h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (z^2)]
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (z^2)]
  induction k with
  | zero => simp [mass, zero]
  | succ k ih =>
    simp only [mass, step]
    nlinarith only [ih, convex (b k) (delta (k+1))]

/-- Checkpoints n+1 through 2n furnish n copies of the same normalized
lower bound. All data and arithmetic remain in the natural numbers. -/
theorem checkpoint_mass {b : ℕ → ℕ} {H C n : ℕ}
    (lower : ∀ k, n < k → k ≤ 2*n → H*4^k ≤ C*b k^2) :
    n*H*4^(2*n) ≤ C*mass b (2*n) := by
  have aux (t : ℕ) (ht : t ≤ n) : t*H*4^(n+t) ≤ C*mass b (n+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have prev := ih (by omega)
      have next := lower (n+t+1) (by omega) (by omega)
      change (t+1)*H*4^(n+t+1) ≤ C*(4*mass b (n+t)+b (n+t+1)^2)
      calc
        _ = 4*(t*H*4^(n+t)) + H*4^(n+t+1) := by
          rw [pow_succ (4:ℕ) (n+t)]
          ring
        _ ≤ 4*(C*mass b (n+t)) + C*b (n+t+1)^2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 prev) next
        _ = _ := by ring
  simpa only [two_mul] using aux n le_rfl

/-- If all late counts stay above threshold, their increments have positive
energy after the peak is removed. -/
theorem increment_mass {b delta : ℕ → ℕ} {H d n : ℕ} (hn : 0<n)
    (zero : b 0=0) (step : ∀ k, b (k+1)=b k+delta (k+1))
    (lower : ∀ k, n<k → k≤2*n → H*4^k ≤ (52*d*n)*b k^2) :
    H*4^(2*n) ≤ 208*d*mass delta (2*n) := by
  have c := checkpoint_mass lower
  have h := hardy zero step (2*n)
  have hb : mass b (2*n) ≤ 4*mass delta (2*n) := by omega
  have t := c.trans (Nat.mul_le_mul_left (52*d*n) hb)
  have scaled : n*(H*4^(2*n)) ≤ n*(208*d*mass delta (2*n)) := by
    calc
      _ = n*H*4^(2*n) := by ring
      _ ≤ (52*d*n)*(4*mass delta (2*n)) := t
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left scaled hn

/-- A large baseline count has doubled by all of the selected late
checkpoints, unless an index already certifies the required thin scale. -/
theorem late_lower {H m d n j k c : ℕ}
    (hH : 0 < H) (_hd : 0 < d) (hpeak : m^2 ≤ 4*H)
    (hk : n < k) (hind : j+2*k ≤ 13*n) (hexp : 208*d*n ≤ 4^n)
    (thick : H*4^k < d*c^2*(j+2*k)) :
    H*4^k ≤ (52*d*n)*(c-m)^2 := by
  have upperPower := Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) (show n+1 ≤ k by omega)
  rw [pow_succ] at upperPower
  have posPower : 0 < (4:ℕ)^n := by positivity
  have exp : 208*d*n < 4^k := by omega
  have weak := Nat.mul_le_mul_left (d*c^2) hind
  have hm : 2*m ≤ c := by
    by_contra! small
    have sq : c^2 ≤ (2*m)^2 := Nat.pow_le_pow_left small.le 2
    have bound : c^2 ≤ 16*H := by nlinarith only [sq,hpeak]
    have upper := Nat.mul_le_mul (Nat.mul_le_mul_left d bound) hind
    have contradicts := Nat.mul_lt_mul_of_pos_left exp hH
    nlinarith only [thick,upper,contradicts]
  have sq : c^2 ≤ (2*(c-m))^2 :=
    Nat.pow_le_pow_left (by omega) 2
  have compare := Nat.mul_le_mul_right (13*n) (Nat.mul_le_mul_left d sq)
  nlinarith only [thick,weak,compare]

end W96PeakHardy
