import Rule30MixedMasks
import Rule30MaskedDeadline

/-! # Periodic mixtures with at least nine white ticks after each motif

A block consists of its five-bit motif, nine required white ticks and an
arbitrary number of additional white ticks. The eastern strip keeps its
admission state throughout the extra padding. Starting after two blocks,
equal labels at equal offsets have equal masked eastern observations.
-/

namespace W51.MixedClock.Padded

/-- Offset of block b from the proposed onset. -/
def span (extra : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => span extra b + 14 + extra b

/-- The clock equals the selected motif and its required and extra padding at every block. -/
def follows (N : ℕ) (sel : ℕ → Bool) (extra : ℕ → ℕ) : Prop :=
  ∀ b j : ℕ, j < 14 + extra b →
    Rule30.centerColumn (N + span extra b + j) = if j < 14 then symbol (sel b) j else false

private def grade : ℕ → Stage
  | 0 => .fresh
  | 1 => .once
  | _ + 2 => .stable

private theorem grade_next (b : ℕ) : grade (b + 1) = advance (grade b) := by
  cases b with
  | zero => rfl
  | succ b => cases b <;> rfl

private theorem grade_stable (b : ℕ) (hb : 2 ≤ b) : grade b = .stable := by
  cases b with
  | zero => omega
  | succ b =>
    cases b with
    | zero => omega
    | succ b => rfl

private theorem core_phase {N : ℕ} {sel : ℕ → Bool} {extra : ℕ → ℕ} (hc : follows N sel extra)
    (b : ℕ) (l : Stage) (entry : phase l (sel b) 0 (take (N + span extra b)) = true)
    (j : ℕ) (hj : j ≤ 14) :
    phase l (sel b) j (take (N + span extra b + j)) = true := by
  induction j with
  | zero => exact entry
  | succ j ih =>
    have hj' : j < 14 := by omega
    have wall := hc b j (by omega)
    rw [if_pos hj'] at wall
    rw [show N + span extra b + (j + 1) = (N + span extra b + j) + 1 by omega, take_succ, wall]
    exact tick_admit l (sel b) j hj' _ _ (ih (by omega))

private theorem pad_phase {N : ℕ} {sel : ℕ → Bool} {extra : ℕ → ℕ} (hc : follows N sel extra)
    (b : ℕ) (l : Stage) (entry : phase l (sel b) 0 (take (N + span extra b)) = true)
    (k : ℕ) (hk : k ≤ extra b) :
    phase (advance l) (sel (b + 1)) 0 (take (N + span extra b + 14 + k)) = true := by
  induction k with
  | zero =>
    exact restart_admit l (sel b) (sel (b + 1)) _ (core_phase hc b l entry 14 (by decide))
  | succ k ih =>
    have wall := hc b (14 + k) (by omega)
    rw [if_neg (by omega : ¬ 14 + k < 14)] at wall
    have wall' : Rule30.centerColumn (N + span extra b + 14 + k) = false := by
      simpa only [Nat.add_assoc] using wall
    rw [show N + span extra b + 14 + (k + 1) = (N + span extra b + 14 + k) + 1 by omega,
      take_succ, wall']
    exact idle_admit (advance l) (sel (b + 1)) (sel (b + 1)) _ _ (ih (by omega))

private theorem entry {N : ℕ} {sel : ℕ → Bool} {extra : ℕ → ℕ} (hc : follows N sel extra)
    (b : ℕ) : phase (grade b) (sel b) 0 (take (N + span extra b)) = true := by
  induction b with
  | zero => exact initial_admit _ _
  | succ b ih =>
    have endPad := pad_phase hc b (grade b) ih (extra b) (Nat.le_refl _)
    simpa only [grade_next, span, Nat.add_assoc] using endPad

private theorem core_stable {N : ℕ} {sel : ℕ → Bool} {extra : ℕ → ℕ} (hc : follows N sel extra)
    (b j : ℕ) (hb : 2 ≤ b) (hj : j < 14) :
    phase .stable (sel b) j (take (N + span extra b + j)) = true := by
  have h := core_phase hc b (grade b) (entry hc b) j (by omega)
  simpa only [grade_stable b hb] using h

private theorem pad_one {N : ℕ} {sel : ℕ → Bool} {extra : ℕ → ℕ} (hc : follows N sel extra)
    (b j : ℕ) (hb : 2 ≤ b) (lo : 14 ≤ j) (hi : j < 14 + extra b) :
    (take (N + span extra b + j)).one = true := by
  have h := pad_phase hc b (grade b) (entry hc b) (j - 14) (by omega)
  rw [grade_stable b hb] at h
  have time : N + span extra b + 14 + (j - 14) = N + span extra b + j := by omega
  rw [time] at h
  exact stable_idle _ _ h

private theorem pair_offset {N : ℕ} {sel : ℕ → Bool} {extra : ℕ → ℕ} (hc : follows N sel extra)
    (b c j : ℕ) (hb : 2 ≤ b) (hc' : 2 ≤ c) (hm : sel c = sel b)
    (hjb : j < 14 + extra b) (hjc : j < 14 + extra c) :
    Rule30.centerColumn (N + span extra b + j) = Rule30.centerColumn (N + span extra c + j) ∧
    (Rule30.centerColumn (N + span extra b + j) || Rule30.state (N + span extra b + j) 1) =
      (Rule30.centerColumn (N + span extra c + j) || Rule30.state (N + span extra c + j) 1) := by
  let t := N + span extra b + j
  let u := N + span extra c + j
  have atB := hc b j hjb
  have atC := hc c j hjc
  rw [hm] at atC
  refine ⟨atB.trans atC.symm, ?_⟩
  change (Rule30.centerColumn t || (take t).one) = (Rule30.centerColumn u || (take u).one)
  by_cases hj : j < 14
  · have hx := core_stable hc b j hb hj
    have hy := core_stable hc c j hc' hj
    rw [hm] at hy
    change (Rule30.centerColumn (N + span extra b + j) || (take t).one) =
      (Rule30.centerColumn (N + span extra c + j) || (take u).one)
    rw [atB, atC, if_pos hj]
    exact stable_masked (sel b) j hj _ _ hx hy
  · have ht : (take t).one = true := pad_one hc b j hb (by omega) hjb
    have hu : (take u).one = true := pad_one hc c j hc' (by omega) hjc
    simp only [ht, hu, Bool.or_true]

private theorem span_period (extra : ℕ → ℕ) (p : ℕ) (hp : ∀ b, extra (b + p) = extra b)
    (b : ℕ) : span extra (b + p) = span extra b + span extra p := by
  induction b with
  | zero => simp [span]
  | succ b ih =>
    rw [show b + 1 + p = (b + p) + 1 by omega]
    change span extra (b + p) + 14 + extra (b + p) =
      (span extra b + 14 + extra b) + span extra p
    rw [ih, hp b]
    omega

private theorem span_ge (extra : ℕ → ℕ) (b : ℕ) : b ≤ span extra b := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih => change b + 1 ≤ span extra b + 14 + extra b; omega

private theorem locate (extra : ℕ → ℕ) (k : ℕ) :
    ∃ b j : ℕ, 2 ≤ b ∧ j < 14 + extra b ∧ span extra 2 + k = span extra b + j := by
  induction k with
  | zero => exact ⟨2, 0, by decide, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨b, j, hb, hj, h⟩ := ih
    by_cases insideBlock : j + 1 < 14 + extra b
    · exact ⟨b, j + 1, hb, insideBlock, by omega⟩
    · refine ⟨b + 1, 0, by omega, by omega, ?_⟩
      change span extra 2 + (k + 1) = (span extra b + 14 + extra b) + 0
      omega

/-- At every onset, all jointly periodic choices of motif and extra white padding are excluded. -/
theorem no_periodic_padded_mixture (N p : ℕ) (sel : ℕ → Bool) (extra : ℕ → ℕ)
    (hp : 0 < p) (motif_period : ∀ b, sel (b + p) = sel b)
    (padding_period : ∀ b, extra (b + p) = extra b) : ¬ follows N sel extra := by
  intro hc
  let T := N + span extra 2
  let U := T + span extra p
  have ages : T < U := by
    have hp' := span_ge extra p
    dsimp [T, U]
    omega
  have paired (k : ℕ) :
      Rule30.centerColumn (T + k) = Rule30.centerColumn (U + k) ∧
      (Rule30.centerColumn (T + k) || Rule30.state (T + k) 1) =
        (Rule30.centerColumn (U + k) || Rule30.state (U + k) 1) := by
    obtain ⟨b, j, hb, hj, loc⟩ := locate extra k
    have cyc := span_period extra p padding_period b
    have ht : T + k = N + span extra b + j := by dsimp [T]; omega
    have hu : U + k = N + span extra (b + p) + j := by dsimp [T, U]; omega
    have hjc : j < 14 + extra (b + p) := by simpa only [padding_period b] using hj
    rw [ht, hu]
    exact pair_offset hc b (b + p) j hb (by omega) (motif_period b) hj hjc
  obtain ⟨k, bad⟩ := masked_distinguishes T U ages (fun k => (paired k).1)
  exact bad (paired k).2

end W51.MixedClock.Padded
