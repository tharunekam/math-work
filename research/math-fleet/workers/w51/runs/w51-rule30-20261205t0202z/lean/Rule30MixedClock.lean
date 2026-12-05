import Rule30MixedMasks
import Rule30FiniteDeadline
import Rule30MaskedDeadline

/-! # Exclusion of periodic mixtures of two fourteen-tick clocks

After two complete blocks, the eastern strip lies in the stable phase set.
Windows at matching phases of the same motif then have equal masked eastern
observations. A period of the motif selector would repeat both observations
from two distinct singleton ages, contradicting masked left-edge separation.
-/

namespace W51.MixedClock

private def stageAt : ℕ → Stage
  | 0 => .fresh
  | 1 => .once
  | _ + 2 => .stable

private theorem stage_next (b : ℕ) : stageAt (b + 1) = advance (stageAt b) := by
  cases b with
  | zero => rfl
  | succ b => cases b <;> rfl

private theorem stage_stable (b : ℕ) (hb : 2 ≤ b) : stageAt b = .stable := by
  cases b with
  | zero => omega
  | succ b =>
    cases b with
    | zero => omega
    | succ b => rfl

/-- The selector chooses one of the two fixed motifs at each block. -/
def followsBlocks (N : ℕ) (sel : ℕ → Bool) : Prop :=
  ∀ b j : ℕ, j < 14 → Rule30.centerColumn (N + 14 * b + j) = symbol (sel b) j

private theorem block_window (N : ℕ) (sel : ℕ → Bool) (hc : followsBlocks N sel)
    (b : ℕ) (l : Stage) (start : phase l (sel b) 0 (take (N + 14 * b)) = true)
    (j : ℕ) (hj : j ≤ 14) :
    phase l (sel b) j (take (N + 14 * b + j)) = true := by
  induction j with
  | zero => exact start
  | succ j ih =>
    have hj' : j < 14 := by omega
    have prev := ih (by omega)
    rw [show N + 14 * b + (j + 1) = (N + 14 * b + j) + 1 by omega,
      take_succ, hc b j hj']
    exact tick_admit l (sel b) j hj' _ _ prev

private theorem block_start (N : ℕ) (sel : ℕ → Bool) (hc : followsBlocks N sel) (b : ℕ) :
    phase (stageAt b) (sel b) 0 (take (N + 14 * b)) = true := by
  induction b with
  | zero => exact initial_admit (sel 0) _
  | succ b ih =>
    have last := block_window N sel hc b (stageAt b) ih 14 (by decide)
    have next := restart_admit (stageAt b) (sel b) (sel (b + 1)) _ last
    rw [stage_next, show N + 14 * (b + 1) = N + 14 * b + 14 by omega]
    exact next

private theorem stable_window (N : ℕ) (sel : ℕ → Bool) (hc : followsBlocks N sel)
    (b j : ℕ) (hb : 2 ≤ b) (hj : j < 14) :
    phase .stable (sel b) j (take (N + 14 * b + j)) = true := by
  have h := block_window N sel hc b (stageAt b) (block_start N sel hc b) j (by omega)
  simpa only [stage_stable b hb] using h

private theorem paired_phase (N : ℕ) (sel : ℕ → Bool) (hc : followsBlocks N sel)
    (p : ℕ) (hper : ∀ b, sel (b + p) = sel b) (b j : ℕ) (hb : 2 ≤ b) (hj : j < 14) :
    Rule30.centerColumn (N + 14 * b + j) = Rule30.centerColumn (N + 14 * (b + p) + j) ∧
    (Rule30.centerColumn (N + 14 * b + j) || Rule30.state (N + 14 * b + j) 1) =
      (Rule30.centerColumn (N + 14 * (b + p) + j) || Rule30.state (N + 14 * (b + p) + j) 1) := by
  let t := N + 14 * b + j
  let u := N + 14 * (b + p) + j
  have ht : Rule30.centerColumn t = symbol (sel b) j := hc b j hj
  have hu : Rule30.centerColumn u = symbol (sel b) j := (hc (b + p) j hj).trans (by rw [hper])
  have hx : phase .stable (sel b) j (take t) = true := stable_window N sel hc b j hb hj
  have hy := stable_window N sel hc (b + p) j (by omega) hj
  rw [hper b] at hy
  refine ⟨ht.trans hu.symm, ?_⟩
  change (Rule30.centerColumn t || (take t).one) = (Rule30.centerColumn u || (take u).one)
  rw [ht, hu]
  exact stable_masked (sel b) j hj _ _ hx hy

/-- No onset of the singleton center can follow a periodic selector of the two motifs. -/
theorem no_periodic_mixed_clock (N p : ℕ) (sel : ℕ → Bool) (hp : 0 < p)
    (hper : ∀ b, sel (b + p) = sel b) : ¬ followsBlocks N sel := by
  intro hc
  let T := N + 28
  let U := N + 28 + 14 * p
  have ages : T < U := by dsimp [T, U]; omega
  have paired (k : ℕ) :
      Rule30.centerColumn (T + k) = Rule30.centerColumn (U + k) ∧
      (Rule30.centerColumn (T + k) || Rule30.state (T + k) 1) =
        (Rule30.centerColumn (U + k) || Rule30.state (U + k) 1) := by
    have hk := Nat.mod_add_div k 14
    have hj : k % 14 < 14 := Nat.mod_lt _ (by decide)
    have ht : T + k = N + 14 * (2 + k / 14) + k % 14 := by dsimp [T]; omega
    have hu : U + k = N + 14 * ((2 + k / 14) + p) + k % 14 := by dsimp [U]; omega
    rw [ht, hu]
    exact paired_phase N sel hc p hper (2 + k / 14) (k % 14) (by omega) hj
  obtain ⟨k, bad⟩ := masked_distinguishes T U ages (fun k => (paired k).1)
  exact bad (paired k).2

end W51.MixedClock
