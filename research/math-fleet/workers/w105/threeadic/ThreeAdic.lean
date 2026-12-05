import Lean

/-!
# Descent at 3 for the ternary residual in Sun's conjecture

All variables are natural numbers. The congruence at 3 first forces both
coordinates of a binary norm to be multiples of 3. Iterating gives an exact
criterion for divisibility by powers of 9.
-/

namespace A308734Research

private theorem three_dvd_coordinates {x y : Nat} (h : 3 ∣ x^2 + y^2) :
    3 ∣ x ∧ 3 ∣ y := by
  have r := Nat.mod_eq_zero_of_dvd h
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at r
  rw [Nat.add_mod, Nat.mul_mod x x, Nat.mul_mod y y] at r
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  constructor <;> apply Nat.dvd_of_mod_eq_zero <;>
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp_all

/-- A binary norm is divisible by 9^k exactly when both coordinates
are divisible by 3^k. -/
theorem nine_pow_dvd_norm_iff (k x y : Nat) :
    9^k ∣ x^2 + y^2 ↔ 3^k ∣ x ∧ 3^k ∣ y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    constructor
    · intro h
      have h3 : 3 ∣ 9^(k+1) := by
        rw [Nat.pow_succ]
        exact ⟨3 * 9^k, by grind⟩
      obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := three_dvd_coordinates (Nat.dvd_trans h3 h)
      have h' : 9 * 9^k ∣ 9 * (p^2 + q^2) := by
        rw [show 9 * 9^k = 9^(k+1) by rw [Nat.pow_succ, Nat.mul_comm],
            show 9 * (p^2 + q^2) = (3*p)^2 + (3*q)^2 by grind]
        exact h
      obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := (ih p q).mp
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) h')
      exact ⟨⟨s, by rw [hs, Nat.pow_succ]; grind⟩,
             ⟨t, by rw [ht, Nat.pow_succ]; grind⟩⟩
    · intro h
      obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := h
      refine ⟨s^2 + t^2, ?_⟩
      have heq : 9^(k+1) = (3^(k+1))^2 := by
        rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      rw [heq]
      grind

/-- If the restricted square contains at least k powers of 3, divisibility
of the full ternary expression by 9^k descends to both free coordinates. -/
theorem three_adic_ternary_descent {k b u x y : Nat} (hk : k ≤ b)
    (h : 9^k ∣ u^2 * 9^b + x^2 + y^2) : 3^k ∣ x ∧ 3^k ∣ y := by
  have hoff : 9^k ∣ u^2 * 9^b :=
    Nat.dvd_trans (Nat.pow_dvd_pow 9 hk) (Nat.dvd_mul_left _ _)
  apply (nine_pow_dvd_norm_iff k x y).mp
  exact (Nat.dvd_add_iff_right hoff).mpr (Nat.add_assoc .. ▸ h)

private theorem nine_pow_eq (k : Nat) : 9^k = (3^k)^2 := by
  rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

/-- A ternary value with 3-adic valuation exactly 2k+1 must use an
exponent b ≤ k in its restricted square. The coefficient v is arbitrary. -/
theorem three_adic_odd_exponent_bound {k u v b x y : Nat} (hu : ¬ 3 ∣ u)
    (h : 3^(2*k+1) * u = v^2 * 9^b + x^2 + y^2) : b ≤ k := by
  apply Classical.byContradiction
  intro hn
  have hb : k+1 ≤ b := by omega
  obtain ⟨w, hw⟩ : 9^(k+1) ∣ v^2 * 9^b :=
    Nat.dvd_trans (Nat.pow_dvd_pow 9 hb) (Nat.dvd_mul_left _ _)
  have hpow : 3^(2*k+1) = 9^k * 3 := by rw [Nat.pow_succ, Nat.pow_mul]
  have hm : 9^k ∣ v^2 * 9^b + x^2 + y^2 := by
    rw [← h, hpow]
    exact ⟨3*u, Nat.mul_assoc ..⟩
  obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := three_adic_ternary_descent (by omega : k ≤ b) hm
  rw [hpow, hw, Nat.pow_succ] at h
  have scaled : 9^k * (3*u) = 9^k * (9*w + s^2 + t^2) := by
    rw [nine_pow_eq k] at h ⊢
    grind
  have reduced := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 9)) scaled
  have hn3 : 3 ∣ s^2 + t^2 := by omega
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := three_dvd_coordinates hn3
  apply hu
  refine ⟨w + w + w + 3*i^2 + 3*j^2, ?_⟩
  grind

/-- The bound for the restricted square (2^a * 3^b)^2 in Sun's equation. -/
theorem sun_three_adic_exponent_bound {k u a b x y : Nat} (hu : ¬ 3 ∣ u)
    (h : 3^(2*k+1) * u = (2^a * 3^b)^2 + x^2 + y^2) : b ≤ k := by
  apply three_adic_odd_exponent_bound (v := 2^a) (x := x) (y := y) hu
  simpa only [Nat.mul_pow, nine_pow_eq] using h

end A308734Research
