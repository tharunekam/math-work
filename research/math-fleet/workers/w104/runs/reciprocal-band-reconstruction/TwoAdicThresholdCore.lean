import Mathlib

/-! Algebraic cores for TWO-ADIC-THRESHOLD.md.
Research-only candidate. Not a formal proof of the reciprocal threshold or H4. -/

namespace MathFleet.W104.TwoAdicThreshold

theorem norm_shift_identity (q A a t J : ℤ)
    (h : (A^2 - 6*A*a + 12*a^2)*t =
      a*(A-4*a) - a*(A-2*a)*q + J*(q^2-q+1)) :
    (J+a*(A-4*a))*(q^2-q+1) =
      (A^2-6*A*a+12*a^2)*t + 2*a^2*q + a*(A-4*a)*q^2 := by
  rw [h]
  ring

theorem edge_norm_factor (Q n a b D : ℤ) :
    (4*n)*(Q*b) + 2*a^2*(2*Q) + a*D*(2*Q)^2 =
      4*Q*(n*b+a^2+a*D*Q) := by
  ring

theorem edge_bracket_even (n₀ a₀ b₀ D₀ Q : ℤ) :
    ∃ t : ℤ, (2*n₀+1)*(2*b₀+1)+(2*a₀+1)^2+
      (2*a₀+1)*(4*D₀)*Q = 2*t := by
  refine ⟨2*n₀*b₀+n₀+b₀+2*a₀^2+2*a₀+1+2*(2*a₀+1)*D₀*Q, ?_⟩
  ring

theorem positive_boundary_substitution (L a : ℤ) :
    a*(6*(a-L)-2*L-a) - 4*L*(a-L) + 2*L^2 =
      5*a^2-12*L*a+6*L^2 := by
  ring

theorem positive_boundary_mod8_one (A₀ a₀ : ℤ) :
    ∃ t : ℤ, 5*(4*a₀+1)^2-6*(4*A₀)*(4*a₀+1)+24*A₀^2 = 8*t+5 := by
  refine ⟨10*a₀^2+5*a₀-3*A₀*(4*a₀+1)+3*A₀^2, ?_⟩
  ring

theorem positive_boundary_mod8_three (A₀ a₀ : ℤ) :
    ∃ t : ℤ, 5*(4*a₀+3)^2-6*(4*A₀)*(4*a₀+3)+24*A₀^2 = 8*t+5 := by
  refine ⟨10*a₀^2+15*a₀+5-3*A₀*(4*a₀+3)+3*A₀^2, ?_⟩
  ring

end MathFleet.W104.TwoAdicThreshold
