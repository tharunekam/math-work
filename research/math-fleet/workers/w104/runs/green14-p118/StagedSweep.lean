import LaneIteration

namespace Green14Packed.Sweep.Iteration

/-- Stage intermediate natural numbers so a kernel reduction reuses each computed word. -/
def stagedRound {α : Type} (w : Nat) (broadcast : Nat → Nat) (s : State)
    (k : State → α) : α :=
  stage (s.blue ||| redPass w s.red 108 0) fun blue =>
  pairStage (bluePass w blue 15 (s.red &&& blue) 0) fun bad added =>
  stage (s.red ||| added) fun red =>
  stage (removeBits s.alive (folded w (bad ||| (red &&& blue)))) fun active =>
  stage (broadcast active) fun mask =>
  stage (red &&& mask) fun redMasked =>
  stage (blue &&& mask) fun blueMasked =>
  k ⟨redMasked, blueMasked, active⟩

theorem stagedRound_eq {α : Type} (w : Nat) (broadcast : Nat → Nat) (s : State)
    (k : State → α) : stagedRound w broadcast s k = k (round w broadcast s) := by
  simp only [stagedRound, stage_eq, pairStage_eq, round]

def killed (w : Nat) (broadcast : Nat → Nat) : Nat → State → Bool
  | 0, s => s.alive == 0
  | fuel+1, s => stagedRound w broadcast s fun next =>
    if next.alive = 0 then true else killed w broadcast fuel next

theorem killed_sound {w l : Nat} {c : Nat → Bool} (hl : l < w)
    (noRed : NoRedTriples c) (noBlue : NoBlueRuns c) (broadcast : Nat → Nat)
    (fuel : Nat) (s : State) (dead : killed w broadcast fuel s = true) :
    ¬ Realizes w l c s := by
  intro real
  induction fuel generalizing s with
  | zero =>
    have eq : s.alive = 0 := beq_iff_eq.mp dead
    have live := real.2.2
    simp [eq] at live
  | succ n ih =>
    rw [killed, stagedRound_eq] at dead
    have next := round_realizes hl noRed noBlue broadcast s real
    split at dead
    next zero =>
      have live := next.2.2
      simp [zero] at live
    next _ => exact ih _ dead next

#print axioms killed_sound

end Green14Packed.Sweep.Iteration
