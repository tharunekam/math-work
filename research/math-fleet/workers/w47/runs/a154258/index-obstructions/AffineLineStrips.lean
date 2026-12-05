module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace A154258.IndexObstructions

/-- An affine line can run in either direction in either index. Congruence of
    the signed parameter forces congruence of both natural index representatives. -/
theorem affine_parameter_congruences {T : ℤ} {a b h k u v : ℤ} {s t s₀ t₀ : ℕ}
    (parameter : u ≡ v [ZMOD T])
    (linearIndex : (s : ℤ) ≡ a + h * u [ZMOD T])
    (squareIndex : (t : ℤ) ≡ b + k * u [ZMOD T])
    (baseLinear : (s₀ : ℤ) ≡ a + h * v [ZMOD T])
    (baseSquare : (t₀ : ℤ) ≡ b + k * v [ZMOD T]) :
    (s : ℤ) ≡ (s₀ : ℤ) [ZMOD T] ∧ (t : ℤ) ≡ (t₀ : ℤ) [ZMOD T] :=
  ⟨linearIndex.trans (((parameter.mul_left h).add_left a).trans baseLinear.symm),
   squareIndex.trans (((parameter.mul_left k).add_left b).trans baseSquare.symm)⟩

/-- If an input matches the base shift modulo a prime divisor, every
    representation on its affine parameter class has that prime as its residual.
    The period hypothesis applies to the Fibonacci values themselves. -/
theorem prime_residual_on_affine_line {p residual n s t s₀ t₀ : ℕ}
    {T a b h k u v : ℤ} (hp : p.Prime) (hr : residual.Prime)
    (periodic : ∀ i j : ℕ, (i : ℤ) ≡ (j : ℤ) [ZMOD T] → Nat.fib i ≡ Nat.fib j [MOD p])
    (parameter : u ≡ v [ZMOD T])
    (linearIndex : (s : ℤ) ≡ a + h * u [ZMOD T])
    (squareIndex : (t : ℤ) ≡ b + k * u [ZMOD T])
    (baseLinear : (s₀ : ℤ) ≡ a + h * v [ZMOD T])
    (baseSquare : (t₀ : ℤ) ≡ b + k * v [ZMOD T])
    (target : n ≡ Nat.fib s₀ + Nat.fib t₀ ^ 2 [MOD p])
    (representation : residual + (Nat.fib s + Nat.fib t ^ 2) = n) :
    residual = p := by
  obtain ⟨left, right⟩ := affine_parameter_congruences parameter linearIndex squareIndex
    baseLinear baseSquare
  have shift : Nat.fib s + Nat.fib t ^ 2 ≡ Nat.fib s₀ + Nat.fib t₀ ^ 2 [MOD p] :=
    (periodic s s₀ left).add ((periodic t t₀ right).pow 2)
  have hit : residual + (Nat.fib s + Nat.fib t ^ 2) ≡ Nat.fib s + Nat.fib t ^ 2 [MOD p] := by
    rw [representation]
    exact target.trans shift.symm
  exact ((Nat.prime_dvd_prime_iff_eq hp hr).mp (Nat.add_modEq_right_iff.mp hit)).symm

end A154258.IndexObstructions

#print axioms A154258.IndexObstructions.affine_parameter_congruences
#print axioms A154258.IndexObstructions.prime_residual_on_affine_line
