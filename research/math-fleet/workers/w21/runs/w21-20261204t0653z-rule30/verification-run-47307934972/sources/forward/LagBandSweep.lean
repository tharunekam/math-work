import W21Rule30.SeedSupport

/-!
# Visits to pairs of depths by actual temporal disagreements

Depth zero is the left edge of the later of the two singleton rows.
Left permutivity reconstructs two cells at the earlier time from two
adjacent cells at each of two consecutive times. A quiet pair sustained
for long enough would reconstruct an impossible agreement at depth zero.
-/

namespace MathFleetW21Rule30

/-- Compare two ages at one site, at depth `k` from the later left edge. -/
def lagBandDifferent (p t k : ℕ) : Prop :=
  Rule30.state t ((k : ℤ) - (t : ℤ) - (p : ℤ)) ≠
    Rule30.state (t+p) ((k : ℤ) - (t : ℤ) - (p : ℤ))

private theorem sweep_black_edge (t : ℕ) :
    Rule30.state t (0 - (t : ℤ)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Rule30.state (t+1) (0 - ((t+1 : ℕ) : ℤ)) = true
    rw [Rule30.state_succ]
    unfold Rule30.step
    have hl := state_eq_false_of_lt_neg_time t (0 - ((t+1 : ℕ) : ℤ) - 1) (by omega)
    have hc := state_eq_false_of_lt_neg_time t (0 - ((t+1 : ℕ) : ℤ)) (by omega)
    rw [hl, hc, show (0 : ℤ) - ((t+1 : ℕ) : ℤ) + 1 = 0 - (t : ℤ) by omega,
        ih] <;> rfl

/-- The later left edge lies in the earlier row's white exterior. -/
theorem lag_band_edge (p : ℕ) (hp : 0 < p) (t : ℕ) :
    lagBandDifferent p t 0 := by
  have early := state_eq_false_of_lt_neg_time t
    ((0 : ℤ) - (t : ℤ) - (p : ℤ)) (by omega)
  have late := sweep_black_edge (t+p)
  unfold lagBandDifferent
  simp only [Nat.cast_zero]
  rw [early, show (0 : ℤ) - (t : ℤ) - (p : ℤ) = 0 - ((t+p : ℕ) : ℤ) by omega,
      late]
  decide

private def sweepCell (p q t k : ℕ) : Bool :=
  Rule30.state (t+q) ((k : ℤ) - (t : ℤ) - (p : ℤ))

private theorem sweep_step (p q t k : ℕ) :
    sweepCell p q (t+1) (k+2) = xor (sweepCell p q t k)
      (sweepCell p q t (k+1) || sweepCell p q t (k+2)) := by
  unfold sweepCell
  rw [show t+1+q = (t+q)+1 by omega, Rule30.state_succ]
  unfold Rule30.step
  rw [show ((k+2 : ℕ) : ℤ) - ((t+1 : ℕ) : ℤ) - (p : ℤ) - 1 =
        (k : ℤ) - (t : ℤ) - (p : ℤ) by omega,
      show ((k+2 : ℕ) : ℤ) - ((t+1 : ℕ) : ℤ) - (p : ℤ) + 1 =
        ((k+2 : ℕ) : ℤ) - (t : ℤ) - (p : ℤ) by omega,
      show ((k+2 : ℕ) : ℤ) - ((t+1 : ℕ) : ℤ) - (p : ℤ) =
        ((k+1 : ℕ) : ℤ) - (t : ℤ) - (p : ℤ) by omega]

private theorem restore_lag_agreement {p t k : ℕ}
    (next : ¬ lagBandDifferent p (t+1) (k+2))
    (mid : ¬ lagBandDifferent p t (k+1)) (right : ¬ lagBandDifferent p t (k+2)) :
    ¬ lagBandDifferent p t k := by
  have hn : sweepCell p 0 (t+1) (k+2) = sweepCell p p (t+1) (k+2) :=
    Classical.byContradiction next
  have hm : sweepCell p 0 t (k+1) = sweepCell p p t (k+1) :=
    Classical.byContradiction mid
  have hr : sweepCell p 0 t (k+2) = sweepCell p p t (k+2) :=
    Classical.byContradiction right
  rw [sweep_step, sweep_step, hm, hr] at hn
  have cancel (a b c : Bool) (h : xor a c = xor b c) : a = b := by
    cases a <;> cases b <;> cases c <;> simp_all
  intro diff
  exact diff (cancel _ _ _ hn)

private theorem no_quiet_lag_pair (p : ℕ) (hp : 0 < p) (n s : ℕ) :
    ¬ (∀ u : ℕ, s ≤ u → u ≤ s+n+1 →
      ¬ lagBandDifferent p u (2*n+1) ∧ ¬ lagBandDifferent p u (2*n+2)) := by
  induction n with
  | zero =>
    intro quiet
    obtain ⟨h1, h2⟩ := quiet s (by omega) (by omega)
    have later := (quiet (s+1) (by omega) (by omega)).2
    exact (restore_lag_agreement (p := p) (t := s) (k := 0) later h1 h2)
      (lag_band_edge p hp s)
  | succ n ih =>
    intro quiet
    rw [show 2*(n+1)+1 = 2*n+3 by omega,
        show 2*(n+1)+2 = 2*n+4 by omega] at quiet
    apply ih
    intro u hu hlim
    have now := quiet u hu (by omega)
    have after := quiet (u+1) (by omega) (by omega)
    have back := restore_lag_agreement (p := p) (t := u) (k := 2*n+2)
      after.2 now.1 now.2
    exact ⟨restore_lag_agreement (p := p) (t := u) (k := 2*n+1)
      after.1 back now.1, back⟩

/-- Every interval of `m+1` ages contains a discrepancy at one of the
two adjacent depths ending at `2*m` from the later left edge. -/
theorem lag_band_pair_hit (p : ℕ) (hp : 0 < p) (m : ℕ) (hm : 0 < m) (s : ℕ) :
    ∃ u : ℕ, s ≤ u ∧ u ≤ s+m ∧
      (lagBandDifferent p u (2*m-1) ∨ lagBandDifferent p u (2*m)) := by
  cases m with
  | zero => omega
  | succ n =>
    by_contra no
    apply no_quiet_lag_pair p hp n s
    intro u hu hlim
    constructor
    · intro hit
      exact no ⟨u, hu, by omega, Or.inl (by
        rw [show 2*(n+1)-1 = 2*n+1 by omega]
        exact hit)⟩
    · intro hit
      exact no ⟨u, hu, by omega, Or.inr (by
        rw [show 2*(n+1) = 2*n+2 by omega]
        exact hit)⟩

end MathFleetW21Rule30
