import Rule30DyadicDetector
import Rule30TriangularRewind

/-! Compute a physical dyadic probe without evolving for 2^d ticks. -/
namespace W51.PhysicalRewind

open W51.ForcedEast W51.RootCriterion

private abbrev initial (N : ℕ) (j : ℕ) := Rule30.state N ((j+1 : ℕ) : ℤ)

private theorem exterior (N : ℕ) (w : ℕ → Bool) (t i : ℕ) (hi : N+t < i) :
    east w (initial N) t i = false := by
  induction t generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ j => exact W51.TwoFronts.right_exterior _ _ (by omega)
  | succ t ih =>
    cases i with
    | zero => omega
    | succ j =>
      rw [east_succ, ih j (by omega), ih (j+1) (by omega), ih (j+2) (by omega)]
      rfl

/-- The right-moving frame on the driven half. At elapsed time t only
the prefix through N+t represents physical sites of the half-line. -/
def frame (N : ℕ) (w : ℕ → Bool) (t d : ℕ) :=
  east w (initial N) t (N+t-d)

theorem frame_tick (N : ℕ) (w : ℕ → Bool) (t d : ℕ) (hd : d ≤ N+t) :
    frame N w (t+1) d = W51.Rewind.step (frame N w t) d := by
  change east w (initial N) (t+1) (N+(t+1)-d) = _
  rw [show N+(t+1)-d = (N+t-d)+1 by omega, east_succ]
  cases d with
  | zero =>
    simp only [Nat.sub_zero, W51.Rewind.step, frame]
    rw [exterior N w t (N+t+1) (by omega), exterior N w t (N+t+2) (by omega)]
    cases east w (initial N) t (N+t) <;> rfl
  | succ d =>
    cases d with
    | zero =>
      change xor _ (_ || _) = xor (east w (initial N) t (N+t-1)) (east w (initial N) t (N+t-0))
      rw [exterior N w t (N+t-1+2) (by omega), show N+t-1+1 = N+t-0 by omega]
      cases east w (initial N) t (N+t-0) <;> rfl
    | succ d =>
      change xor _ (_ || _) = xor (east w (initial N) t (N+t-(d+2)))
        (east w (initial N) t (N+t-(d+1)) || east w (initial N) t (N+t-d))
      rw [show N+t-(d+2)+1 = N+t-(d+1) by omega, show N+t-(d+2)+2 = N+t-d by omega]

theorem frame_iterate (N : ℕ) (w : ℕ → Bool) (t k d : ℕ) (hd : d ≤ N+t) :
    ∀ j ≤ d, frame N w (t+k) j = (W51.Rewind.step^[k]) (frame N w t) j := by
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    rw [Nat.add_succ, frame_tick N w (t+k) j (by omega), Function.iterate_succ_apply']
    exact W51.Rewind.step_local _ _ j (fun i hi => ih i (by omega))

/-- At depth d the 2^d-time probe only requires the driven row at absolute
age d, up to distance d from its edge, followed by d triangular inversions. -/
theorem probe_eq_rewind (N p d : ℕ) (hd : N ≤ d) :
    W51.DyadicDetector.probe N p d =
      (W51.Rewind.back^[d]) (frame N (guess N p) (d-N)) d := by
  have bound := W51.DyadicDetector.le_pow d
  have h := frame_iterate N (guess N p) (d-N) (2^d-d) d (by omega) d (by omega)
  rw [W51.Rewind.dyadic_rewind] at h
  change east (guess N p) (initial N) (2^d-N) (2^d-d) = _
  change east (guess N p) (initial N) (d-N+(2^d-d)) (N+(d-N+(2^d-d))-d) = _ at h
  simpa only [show d-N+(2^d-d) = 2^d-N by omega, show N+(2^d-N) = 2^d by omega] using h

end W51.PhysicalRewind
