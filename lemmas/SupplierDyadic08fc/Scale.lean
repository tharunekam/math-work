import Init

/-!
# Integer conversion from Euler gaps to scaled dyadic masses

These arithmetic lemmas clear the common binary denominator without assuming
the desired mass conclusions. The forest application supplies their Euler-gap
and telescope inequalities from its actual products.

Mathematical argument: W154, DYADIC-SUBTREE-TAIL.md.
Formalization: sess-20261211-2258-08fc.
-/

namespace SupplierDyadic08fc

private theorem gap_split (E P A : Nat) (lower : P ≤ E) :
    A * (E - P) + A * P = A * E := by
  rw [← Nat.mul_add, Nat.sub_add_cancel lower]

private theorem threshold_balance (X E P : Nat) (hx : 1 ≤ X) (lower : P ≤ E) :
    (X ^ 2 - X + 1) * E + (X - 1) * E =
      X ^ 2 * P + X ^ 2 * (E - P) := by
  have square : X ≤ X ^ 2 := calc
    X = X * 1 := by omega
    _ ≤ X * X := Nat.mul_le_mul_left X hx
    _ = X ^ 2 := (Nat.pow_two X).symm
  have coefficient : X ^ 2 - X + 1 + (X - 1) = X ^ 2 := by omega
  rw [← Nat.add_mul, coefficient]
  have split := gap_split E P (X ^ 2) lower
  omega

private theorem binary_gap_scale (H L : Nat) (level : L ≤ H) :
    2 ^ (H - L) * (2 ^ L - 1) = 2 ^ H - 2 ^ (H - L) := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, Nat.sub_add_cancel level]

private theorem binary_square_scale (H L : Nat) (level : L ≤ H) :
    2 ^ (H - L) * (2 ^ L) ^ 2 = 2 ^ (H + L) := by
  rw [← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  omega

/-- The strict Euler cap converts an upper Euler-gap estimate into mass below
the full common binary denominator. -/
theorem scaled_mass_lt (M E P H L : Nat) (lower : P ≤ E)
    (cap : 2 ^ L * E < (2 ^ L + 1) * P)
    (weighted : M * P ≤ 2 ^ (H + L) * (E - P)) : M < 2 ^ H := by
  have split := gap_split E P (2 ^ L) lower
  have cap_expanded : 2 ^ L * E < 2 ^ L * P + P := by
    simpa only [Nat.add_mul, Nat.one_mul] using cap
  have gap_cap : 2 ^ L * (E - P) < P := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := P)
  calc
    M * P ≤ 2 ^ (H + L) * (E - P) := weighted
    _ = 2 ^ H * (2 ^ L * (E - P)) := by rw [Nat.pow_add]; ac_rfl
    _ < 2 ^ H * P := Nat.mul_lt_mul_of_pos_left gap_cap (Nat.pow_pos (by decide))

/-- The cleared component threshold and genuine telescope yield the weak
dyadic mass threshold at the exact common denominator. -/
theorem scaled_mass_near (M E P H L : Nat) (positive : 0 < E) (lower : P ≤ E)
    (level : L ≤ H)
    (threshold : (2 ^ L) ^ 2 * P ≤ ((2 ^ L) ^ 2 - 2 ^ L + 1) * E)
    (telescope : 2 ^ (H + L) * (E - P) ≤ M * E) :
    2 ^ H - 2 ^ (H - L) ≤ M := by
  have balance := threshold_balance (2 ^ L) E P (Nat.pow_pos (by decide)) lower
  have gap : (2 ^ L - 1) * E ≤ (2 ^ L) ^ 2 * (E - P) := by omega
  have comparison : (2 ^ H - 2 ^ (H - L)) * E ≤ M * E := calc
    _ = (2 ^ (H - L) * (2 ^ L - 1)) * E := by rw [binary_gap_scale H L level]
    _ = 2 ^ (H - L) * ((2 ^ L - 1) * E) := by ac_rfl
    _ ≤ 2 ^ (H - L) * ((2 ^ L) ^ 2 * (E - P)) :=
      Nat.mul_le_mul_left _ gap
    _ = (2 ^ (H - L) * (2 ^ L) ^ 2) * (E - P) := by ac_rfl
    _ = 2 ^ (H + L) * (E - P) := by rw [binary_square_scale H L level]
    _ ≤ M * E := telescope
  exact Nat.le_of_mul_le_mul_right comparison positive

/-- A strict cleared component threshold produces the strict dyadic threshold,
while the telescope retains its original non-strict inequality. -/
theorem scaled_mass_near_strict (M E P H L : Nat) (positive : 0 < E)
    (lower : P ≤ E) (level : L ≤ H)
    (threshold : (2 ^ L) ^ 2 * P < ((2 ^ L) ^ 2 - 2 ^ L + 1) * E)
    (telescope : 2 ^ (H + L) * (E - P) ≤ M * E) :
    2 ^ H - 2 ^ (H - L) < M := by
  have balance := threshold_balance (2 ^ L) E P (Nat.pow_pos (by decide)) lower
  have gap : (2 ^ L - 1) * E < (2 ^ L) ^ 2 * (E - P) := by omega
  have comparison : (2 ^ H - 2 ^ (H - L)) * E < M * E := calc
    _ = (2 ^ (H - L) * (2 ^ L - 1)) * E := by rw [binary_gap_scale H L level]
    _ = 2 ^ (H - L) * ((2 ^ L - 1) * E) := by ac_rfl
    _ < 2 ^ (H - L) * ((2 ^ L) ^ 2 * (E - P)) :=
      Nat.mul_lt_mul_of_pos_left gap (Nat.pow_pos (by decide))
    _ = (2 ^ (H - L) * (2 ^ L) ^ 2) * (E - P) := by ac_rfl
    _ = 2 ^ (H + L) * (E - P) := by rw [binary_square_scale H L level]
    _ ≤ M * E := telescope
  exact (Nat.mul_lt_mul_right positive).mp comparison

end SupplierDyadic08fc
