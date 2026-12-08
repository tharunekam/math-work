import CubicFreezing
import PhaseBudgetPowerRecurrence

namespace E138Regularity.CubicFreezing

open Polynomial

/-- A full partition of an ordinary interval for a polynomial phase of
arbitrary degree. Every part has the registered power length, every original
site belongs to its unique cell, and the phase oscillation is bounded there. -/
theorem freeze_polynomial_all_degrees (d : ℕ) :
    ∀ (f : ℝ[X]), f.natDegree≤d → ∀ (ε : ℝ), 0<ε → ε≤1 → ∀ N : ℕ,
    2/ε≤(N:ℝ)^powerBudget d →
      Partition N (fun b r m => (N:ℝ)^powerBudget d≤(m:ℝ) ∧
        ∃ w : ℂ, ‖w‖=1 ∧ ∀ j, j<m →
          ‖phase (f.eval ((b+j*r:ℕ):ℝ))-w‖≤ε) := by
  induction d with
  | zero =>
    intro f hf ε hε _ N large
    exact freeze_zero (Pt:=Partition) (ph:=phase) (cx:=powerBudget)
      (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) f hf ε hε N large
  | succ d ih =>
    exact freeze_succ (Pt:=Partition) (ph:=phase) (cx:=powerBudget)
      (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) d
      (E138Regularity.Higher.phase_budget_power_recurrence d) ih

end E138Regularity.CubicFreezing
