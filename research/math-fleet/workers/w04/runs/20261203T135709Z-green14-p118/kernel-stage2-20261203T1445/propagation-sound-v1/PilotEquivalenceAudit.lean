import PropagationSound
import Lean.Elab.Tactic.Decide
import Init.Data.Nat.Bitwise.Basic

namespace Green14PackedPilot

private def width : Nat := 128
private def lo (n : Nat) : Nat := (1 <<< n) - 1
private def board : Nat := lo (218*width)
private def removeBits (s t : Nat) : Nat := s ^^^ (s &&& t)

private def stage {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n+1 => k (n+1)

private def pairStage {α : Type} (p : Nat × Nat) (k : Nat → Nat → α) : α :=
  match p with
  | (a,b) => stage a fun x => stage b fun y => k x y

private def joinWindows (a m b n shift : Nat) : Nat × Nat :=
  stage (b >>> shift) fun r =>
    (a &&& r, (m &&& r) ||| (a &&& (n >>> shift)))

private def blueWindow (b h : Nat) : Nat × Nat :=
  pairStage (joinWindows b board b board h) fun a2 m2 =>
  pairStage (joinWindows a2 m2 a2 m2 (2*h)) fun a4 m4 =>
  pairStage (joinWindows a4 m4 a4 m4 (4*h)) fun a8 m8 =>
  pairStage (joinWindows a8 m8 a4 m4 (8*h)) fun a12 m12 =>
  pairStage (joinWindows a12 m12 a2 m2 (12*h)) fun a14 m14 =>
  joinWindows a14 m14 b board (14*h)

private def expand15 (x h : Nat) : Nat :=
  stage (x ||| (x <<< h)) fun x2 =>
  stage (x2 ||| (x2 <<< (2*h))) fun x4 =>
  stage (x4 ||| (x4 <<< (4*h))) fun x8 =>
  x8 ||| (x8 <<< (7*h))

private def redPass (r : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | d+1, acc =>
    let step := d+1
    let h := step*width
    let valid := lo ((218-2*step)*width)
    stage (r >>> h) fun b =>
    stage (b >>> h) fun c =>
    stage (acc ||| (b &&& c &&& valid) ||| ((r &&& c &&& valid) <<< h) |||
           ((r &&& b &&& valid) <<< (2*h))) fun acc' =>
    redPass r d acc'

private def bluePass (b : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, bad, newRed => (bad,newRed)
  | d+1, bad, newRed =>
    let step := d+1
    let h := step*width
    let valid := lo ((218-14*step)*width)
    pairStage (blueWindow b h) fun allBlue almost =>
    stage (bad ||| (allBlue &&& valid)) fun bad' =>
    stage (newRed ||| removeBits (expand15 (almost &&& valid) h) b) fun newRed' =>
    bluePass b d bad' newRed'


/-! These equalities compare the original private pilot terms above with
the generic soundness definitions specialized to the original width. -/

private theorem pilotWindow (b h : Nat) : blueWindow b h =
    Green14Packed.Sweep.blueWindow b (Green14Packed.lowMask (218*128)) h := by
  rfl

private theorem pilotExpand (b h : Nat) : expand15 b h = Green14Packed.Sweep.expand b h := by
  rfl

private theorem pilotStageEq {α : Type} (n : Nat) (k : Nat → α) : stage n k = k n := by
  cases n <;> rfl

private theorem pilotPairEq {α : Type} (p : Nat × Nat) (k : Nat → Nat → α) :
    pairStage p k = k p.1 p.2 := by
  cases p
  simp only [pairStage, pilotStageEq]

private theorem pilotRedPass (r d acc : Nat) : redPass r d acc =
    Green14Packed.Sweep.redPass 128 r d acc := by
  induction d generalizing acc with
  | zero => rfl
  | succ d ih =>
    simp only [redPass, Green14Packed.Sweep.redPass, pilotStageEq, Green14Packed.Sweep.stage_eq]
    exact ih _

private theorem pilotBluePass (b d bad acc : Nat) : bluePass b d bad acc =
    Green14Packed.Sweep.bluePass 128 b d bad acc := by
  induction d generalizing bad acc with
  | zero => rfl
  | succ d ih =>
    simp only [bluePass, Green14Packed.Sweep.bluePass, pilotPairEq, Green14Packed.Sweep.pairStage_eq,
      pilotStageEq, Green14Packed.Sweep.stage_eq, pilotWindow, pilotExpand]
    exact ih _ _

private theorem pilotSweepSound {lane r b : Nat} {c : Nat → Bool}
    (hl : lane < 128) (hr : Green14Packed.Sweep.PlaneSound 128 lane c r true)
    (hb : Green14Packed.Sweep.PlaneSound 128 lane c b false)
    (noRed : Green14Packed.Sweep.NoRedTriples c) (noBlue : Green14Packed.Sweep.NoBlueRuns c) :
    let b' := b ||| redPass r 108 0
    let found := bluePass b' 15 (r &&& b') 0
    let r' := r ||| found.2
    Green14Packed.Sweep.PlaneSound 128 lane c r' true ∧
      Green14Packed.Sweep.PlaneSound 128 lane c b' false ∧
      Green14Packed.Sweep.ClearLane 128 lane (found.1 ||| (r' &&& b')) := by
  simp only [pilotRedPass, pilotBluePass]
  exact Green14Packed.Sweep.sweep_sound hl hr hb noRed noBlue

#print axioms pilotWindow
#print axioms pilotExpand
#print axioms pilotRedPass
#print axioms pilotBluePass
#print axioms pilotSweepSound

end Green14PackedPilot
