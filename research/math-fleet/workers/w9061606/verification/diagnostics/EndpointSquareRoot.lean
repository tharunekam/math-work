module
prelude
public import Init.Data.Nat.Lemmas
local notation "ℕ" => Nat
private theorem endpoint_square_root {a b : ℕ} (h : a^2 ≤ b^2) : a ≤ b := by
  exact Nat.le_of_not_lt (fun bad =>
    Nat.not_lt_of_ge h (Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)))
