import Mathlib

/-! # Arithmetic used by the rational-density header transducer -/

namespace DensityHeader

theorem rat_target (δ : ℚ) (hδ : 0 < δ) (n : ℕ) :
    δ.num.natAbs * n / δ.den = ⌊δ * (n : ℚ)⌋.toNat := by
  have hnum : (δ.num.natAbs : ℤ) = δ.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hδ.le)
  have hcast : (δ.num.natAbs : ℚ) = (δ.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hnum
  have hprod : δ * (n : ℚ) = ((δ.num.natAbs * n : ℕ) : ℚ) / (δ.den : ℚ) := by
    rw [Nat.cast_mul, hcast, ← div_mul_eq_mul_div, Rat.num_div_den]
  rw [hprod]
  exact (congrArg Int.toNat (Rat.floor_natCast_div_natCast (δ.num.natAbs * n) δ.den)).symm

private theorem carry_decomposition (p q i : ℕ) :
    p * (i + 1) = ((p * i) % q + p) + q * ((p * i) / q) := by
  have h := Nat.mod_add_div (p * i) q
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem carry_step (p q i : ℕ) (hq : 0 < q) :
    (p * i) / q + ((p * i) % q + p) / q = p * (i + 1) / q := by
  rw [carry_decomposition p q i, Nat.add_mul_div_left _ _ hq]
  exact Nat.add_comm _ _

theorem carry_mod_step (p q i : ℕ) :
    ((p * i) % q + p) % q = p * (i + 1) % q := by
  rw [carry_decomposition p q i, Nat.add_mul_mod_self_left]

theorem carry_bound (p q r : ℕ) (hq : 0 < q) (hr : r < q) : (r + p) / q ≤ p + 1 := by
  have hp : p ≤ p * q := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hq
  have hlt : (r + p) / q < p + 2 := (Nat.div_lt_iff_lt_mul hq).2 (by nlinarith)
  omega

/-- The state records the emitted mark count and the bounded carry, in that order. -/
def carryRun (p q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 =>
    let state := carryRun p q i
    (state.1 + (state.2 + p) / q, (state.2 + p) % q)

theorem carryRun_eq (p q : ℕ) (hq : 0 < q) (n : ℕ) :
    carryRun p q n = (p * n / q, p * n % q) := by
  induction n with
  | zero => simp [carryRun]
  | succ n ih =>
    simp only [carryRun, ih, carry_step p q n hq, carry_mod_step p q n]

theorem bits_halve {n : ℕ} (hn : n ≠ 0) :
    Nat.bits n = decide (n % 2 = 1) :: Nat.bits (n / 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have pos : n / 2 ≠ 0 := by omega
    have rep : n = 2 * (n / 2) := by omega
    rw [he]
    exact
      (calc n.bits = (2 * (n / 2)).bits := congrArg Nat.bits rep
            _ = false :: (n / 2).bits := Nat.bit0_bits _ pos)
  · have rep : n = 2 * (n / 2) + 1 := by omega
    rw [ho]
    exact
      (calc n.bits = (2 * (n / 2) + 1).bits := congrArg Nat.bits rep
            _ = true :: (n / 2).bits := Nat.bit1_bits _)

/-- Consume two unary marks at a time, leaving the parity and one mark per complete pair. -/
def groupPairs : List Bool → Bool × List Bool
  | [] => (false, [])
  | [_] => (true, [])
  | _ :: _ :: xs =>
    let rest := groupPairs xs
    (rest.1, true :: rest.2)

theorem groupPairs_replicate : ∀ n : ℕ,
    groupPairs (List.replicate n true) =
      (decide (n % 2 = 1), List.replicate (n / 2) true)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have hmod : (n + 2) % 2 = n % 2 := by omega
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [hmod, hdiv]
    change ((groupPairs (List.replicate n true)).1, true :: (groupPairs (List.replicate n true)).2) =
      (decide (n % 2 = 1), true :: List.replicate (n / 2) true)
    rw [groupPairs_replicate n]

end DensityHeader
