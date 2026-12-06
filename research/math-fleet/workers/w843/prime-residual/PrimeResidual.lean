import PrimeWindows
import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3

/-! A prime-gap estimate removes an explicit range of offsets from the canonical primorial problem. -/

namespace Fleet687.PrimeWindows

open Filter

/-- The offsets left after a prime gap of exponent `a / b` supplies the short interval. -/
def FarOffsets (a b : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ s : ℕ, ⌈(x : ℝ) ^ (1 + ε)⌉₊ ^ b < s ^ a →
      2 * s + ⌈(x : ℝ) ^ (1 + ε)⌉₊ < primorial x →
      ∃ m ∈ Finset.Icc 1 ⌈(x : ℝ) ^ (1 + ε)⌉₊, (s + m).Coprime (primorial x)

private theorem length_ge_cutoff {x : ℕ} (hx : 1 ≤ x) {ε : ℝ} (he : 0 < ε) :
    x ≤ ⌈(x : ℝ) ^ (1 + ε)⌉₊ := by
  have real_one : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have bound : (x : ℝ) ≤ (x : ℝ) ^ (1 + ε) := by
    calc
      (x : ℝ) = (x : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le real_one (by linarith)
  exact_mod_cast bound.trans (Nat.le_ceil _)

private theorem cubic_condition {a b length s : ℕ} (hL : 1 ≤ length)
    (exponents : 3 * a ≤ 2 * b) (far : length ^ b < s ^ a) :
    length ^ 3 < s ^ 2 := by
  by_contra! small
  have raised : (s ^ a) ^ 2 ≤ (length ^ b) ^ 2 := by
    calc
      (s ^ a) ^ 2 = (s ^ 2) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a 2]
      _ ≤ (length ^ 3) ^ a := Nat.pow_le_pow_left small a
      _ = length ^ (3 * a) := (pow_mul _ _ _).symm
      _ ≤ length ^ (2 * b) := pow_le_pow_right₀ hL exponents
      _ = (length ^ b) ^ 2 := by rw [Nat.mul_comm 2 b, pow_mul]
  exact (not_le_of_gt far) ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp raised)

/-- An improvement on exponent `2/3` removes its whole additional range of offsets.
The first-half period condition and every quantifier in the original residual are preserved. -/
theorem canonical_residual_iff_far {a b : ℕ} (hb : 0 < b) (exponents : 3 * a ≤ 2 * b)
    (gap : ∀ᶠ s : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ s < p ∧ (p - s) ^ b ≤ s ^ a) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3.H2 ↔ FarOffsets a b := by
  constructor
  · intro original ε he
    filter_upwards [original ε he, eventually_ge_atTop 1] with x core hx
    intro s far half
    exact core s (cubic_condition (hx.trans (length_ge_cutoff hx he)) exponents far) half
  · intro narrowed ε he
    obtain ⟨N, windows⟩ := eventually_atTop.mp (primorial_window_of_gap hb gap)
    filter_upwards [narrowed ε he, eventually_ge_atTop (max 1 N)] with x far_offsets hx
    intro s cubic half
    let length := ⌈(x : ℝ) ^ (1 + ε)⌉₊
    have one : 1 ≤ x := (le_max_left 1 N).trans hx
    have x_length : x ≤ length := length_ge_cutoff one he
    by_cases far : length ^ b < s ^ a
    · exact far_offsets s far half
    · have length_s : length ≤ s := by
        by_contra! small
        have smaller : s ^ 2 ≤ length ^ 3 :=
          (Nat.pow_le_pow_left small.le 2).trans
            (pow_le_pow_right₀ (one.trans x_length) (by decide : 2 ≤ 3))
        exact (not_lt_of_ge smaller) cubic
      have xs : x ≤ s := x_length.trans length_s
      exact windows s ((le_max_right 1 N).trans (hx.trans xs)) x length xs (le_of_not_gt far)

end Fleet687.PrimeWindows

#print axioms Fleet687.PrimeWindows.canonical_residual_iff_far
