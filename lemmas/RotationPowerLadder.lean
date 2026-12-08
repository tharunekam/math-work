import Init

namespace RotationPowerLadder

/-- Fixed-point lower and upper bounds on the mantissa of a rational power. -/
structure Bounds (a b Q n k lo hi : Nat) : Prop where
  lower : lo * (b^n * 2^k) ≤ Q * a^n
  upper : Q * a^n ≤ hi * (b^n * 2^k)

/-- The zeroth power has normalized mantissa one. -/
theorem Bounds.zero (a b Q : Nat) : Bounds a b Q 0 0 Q Q := by
  constructor <;> simp

/-- Square the old enclosure, append an exponent digit, and normalize.
The two local inequalities use only the short mantissas and the new digit. -/
theorem Bounds.step {a b Q n k lo hi r c lo' hi' : Nat}
    (h : Bounds a b Q n k lo hi) (hQ : 0 < Q)
    (hlo : lo' * (Q * (b^r * 2^c)) ≤ lo^2 * a^r)
    (hhi : hi^2 * a^r ≤ hi' * (Q * (b^r * 2^c))) :
    Bounds a b Q (n+n+r) (k+k+c) lo' hi' := by
  let D := b^n * 2^k
  have hlow : lo * D ≤ Q * a^n := h.lower
  have hhigh : Q * a^n ≤ hi * D := h.upper
  have squareLow := Nat.mul_le_mul hlow hlow
  have squareHigh := Nat.mul_le_mul hhigh hhigh
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := Q) _ hQ
    calc
      Q * (lo' * (b^(n+n+r) * 2^(k+k+c))) =
        (lo' * (Q * (b^r * 2^c))) * (D*D) := by simp only [D, Nat.pow_add]; ac_rfl
      _ ≤ (lo^2 * a^r) * (D*D) := Nat.mul_le_mul_right _ hlo
      _ = ((lo * D) * (lo * D)) * a^r := by simp only [Nat.pow_two]; ac_rfl
      _ ≤ ((Q * a^n) * (Q * a^n)) * a^r := Nat.mul_le_mul_right _ squareLow
      _ = Q * (Q * a^(n+n+r)) := by simp only [Nat.pow_add]; ac_rfl
  · apply Nat.le_of_mul_le_mul_left (c := Q) _ hQ
    calc
      Q * (Q * a^(n+n+r)) = ((Q * a^n) * (Q * a^n)) * a^r := by
        simp only [Nat.pow_add]; ac_rfl
      _ ≤ ((hi * D) * (hi * D)) * a^r := Nat.mul_le_mul_right _ squareHigh
      _ = (hi^2 * a^r) * (D*D) := by simp only [Nat.pow_two]; ac_rfl
      _ ≤ (hi' * (Q * (b^r * 2^c))) * (D*D) := Nat.mul_le_mul_right _ hhi
      _ = Q * (hi' * (b^(n+n+r) * 2^(k+k+c))) := by simp only [D, Nat.pow_add]; ac_rfl

private theorem factor_pos {b n k : Nat} (hb : 0 < b) : 0 < b^n * 2^k :=
  Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos (by decide : 0 < 2))

private theorem upper_cell {a b Q n k lo hi : Nat}
    (h : Bounds a b Q n k lo hi) (hb : 0 < b) (hhi : hi < 2*Q) :
    a^n < 2^(k+1) * b^n := by
  apply Nat.lt_of_mul_lt_mul_left (a := Q)
  calc
    Q*a^n ≤ hi*(b^n*2^k) := h.upper
    _ < (2*Q)*(b^n*2^k) := Nat.mul_lt_mul_of_pos_right hhi (factor_pos hb)
    _ = Q*(2^(k+1)*b^n) := by simp only [Nat.pow_succ]; ac_rfl

/-- A strict enclosure of the mantissa in (1,2) fixes the binary cell. -/
theorem Bounds.cell {a b Q n k lo hi : Nat} (h : Bounds a b Q n k lo hi)
    (hb : 0 < b) (_hQ : 0 < Q) (hlo : Q < lo) (hhi : hi < 2*Q) :
    2^k * b^n < a^n ∧ a^n < 2^(k+1) * b^n := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := Q)
    calc
      Q*(2^k*b^n) = Q*(b^n*2^k) := by rw [Nat.mul_comm (2^k) (b^n)]
      _ < lo*(b^n*2^k) := Nat.mul_lt_mul_of_pos_right hlo (factor_pos hb)
      _ ≤ Q*a^n := h.lower
  · exact upper_cell h hb hhi

/-- The binary cell can include its left endpoint. -/
theorem Bounds.cell_weak {a b Q n k lo hi : Nat} (h : Bounds a b Q n k lo hi)
    (hb : 0 < b) (hQ : 0 < Q) (hlo : Q ≤ lo) (hhi : hi < 2*Q) :
    2^k * b^n ≤ a^n ∧ a^n < 2^(k+1) * b^n := by
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := Q) _ hQ
    calc
      Q*(2^k*b^n) = Q*(b^n*2^k) := by rw [Nat.mul_comm (2^k) (b^n)]
      _ ≤ lo*(b^n*2^k) := Nat.mul_le_mul_right _ hlo
      _ ≤ Q*a^n := h.lower
  · exact upper_cell h hb hhi

end RotationPowerLadder
