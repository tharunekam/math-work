import OMAStatements.S_mse_3336724

namespace MathFleet.W864

private theorem sequence_addition (h : ℤ) (u : ℕ → ℤ)
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (rec : ∀ n, u (n+2) = h*u (n+1) - u n) (m n : ℕ) :
    u (m+n+1) = u (m+1)*u (n+1) - u m*u n := by
  have pair : ∀ j : ℕ,
      u (m+j+1) = u (m+1)*u (j+1) - u m*u j ∧
      u (m+(j+1)+1) = u (m+1)*u ((j+1)+1) - u m*u (j+1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · simp [h0,h1]
      · change u (m+2) = u (m+1)*u 2 - u m*u 1
        have two : u 2 = h := by simpa [h0,h1] using rec 0
        rw [rec m,two,h1]
        ring
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change u ((m+j+1)+2) = u (m+1)*u ((j+1)+2) - u m*u (j+2)
      have upper : u ((m+j+1)+1) = u (m+1)*u (j+2) - u m*u (j+1) := ih.2
      rw [rec (m+j+1), upper, ih.1, rec (j+1), rec j]
      ring
  exact (pair n).1

/-- Lucas factor identities and the inequality behind the largest-prime bound. -/
theorem lucas_factor_identities :
    (∀ (h : ℤ) (u : ℕ → ℤ), u 0 = 0 → u 1 = 1 →
      (∀ n, u (n+2) = h * u (n+1) - u n) →
      ∀ m, u (2*m+1) = (u (m+1) - u m) * (u (m+1) + u m) ∧
        u (2*(m+1)) = u (m+1) * (u (m+2) - u m)) ∧
    (∀ (g x y : ℕ), g^2 ≤ x → y ≤ g^2*x → y^7 ≤ (g*x*y)^4) := by
  constructor
  · intro h u h0 h1 rec m
    constructor
    · rw [show 2*m+1 = m+m+1 by omega, sequence_addition h u h0 h1 rec m m]
      ring
    · rw [show 2*(m+1) = (m+1)+m+1 by omega, sequence_addition h u h0 h1 rec (m+1) m]
      ring
  · intro g x y hx hy
    calc
      y^7 = y^3*y^4 := by ring
      _ ≤ (g^2*x)^3*y^4 := by gcongr
      _ = (g^4*x^3*y^4)*g^2 := by ring
      _ ≤ (g^4*x^3*y^4)*x := Nat.mul_le_mul_left _ hx
      _ = (g*x*y)^4 := by ring

end MathFleet.W864
