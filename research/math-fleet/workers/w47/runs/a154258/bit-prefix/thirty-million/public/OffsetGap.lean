module

public import Init.Data.Nat.Div.Lemmas
public import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.OffsetBudget

private def productUpTo : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * productUpTo n

private theorem product_pos (k : Nat) : 0 < productUpTo k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

private theorem divides_product {d k : Nat} (pos : 0 < d) (bd : d ≤ k) : d ∣ productUpTo k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : d = k+1
    · subst d
      exact Nat.dvd_mul_right (k+1) _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- Arbitrarily far out, a whole interval of residuals from *every* shift
through H has a proper divisor. This applies at once to every selection of
eligible Fibonacci shifts of size at most H. -/
theorem long_runs_force_unbounded_shifts (H L N : Nat) :
    ∃ start : Nat, N ≤ start ∧ ∀ j ≤ L, ∀ u ≤ H,
      ∃ d : Nat, 1 < d ∧ d < start+j-u ∧ d ∣ start+j-u := by
  let K := H+L+2
  let M := (N+1)*productUpTo K
  have positive : 0 < productUpTo K := product_pos K
  have large : N+1 ≤ M := by
    simpa [M] using (Nat.mul_le_mul_left (N+1) (show 1 ≤ productUpTo K by omega))
  refine ⟨M+H+2, by omega, ?_⟩
  intro j jle u ule
  let d := H+2+j-u
  have db : 1 < d ∧ d ≤ K := by dsimp [d,K]; omega
  have dm : d ∣ M := Nat.dvd_trans (divides_product (by omega) db.2) (Nat.dvd_mul_left _ _)
  have eq : M+H+2+j-u = M+d := by dsimp [d]; omega
  rw [eq]
  exact ⟨d, db.1, by omega, Nat.dvd_add dm (Nat.dvd_refl _)⟩

#print axioms long_runs_force_unbounded_shifts
end A154258.OffsetBudget
