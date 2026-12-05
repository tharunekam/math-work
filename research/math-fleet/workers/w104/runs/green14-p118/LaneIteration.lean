import PropagationSound

/-! Finite iteration of the packed Green14 propagation sweep. The support that
survives a batch can be narrowed by any broadcast mask. Each compatible lane
still has a set activity bit, and every retained red or blue bit stays sound. -/

namespace Green14Packed.Sweep.Iteration

structure State where
  red : Nat
  blue : Nat
  alive : Nat

def Realizes (w l : Nat) (c : Nat → Bool) (s : State) : Prop :=
  PlaneSound w l c s.red true ∧ PlaneSound w l c s.blue false ∧ s.alive.testBit l = true

def foldStage (w x n : Nat) : Nat :=
  (x &&& lowMask (n*w)) ||| (x >>> (n*w))

def folded (w x : Nat) : Nat :=
  [128,64,32,16,8,4,2,1].foldl (foldStage w) x

theorem clear_fold_stage {w l x : Nat} (clear : ClearLane w l x) (n : Nat) :
    ClearLane w l (foldStage w x n) := by
  intro p hit
  rw [foldStage, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    shiftRight_lane] at hit
  rcases hit with hit | hit
  · exact clear p hit.1
  · exact clear (p+n) hit

theorem clear_fold_list {w l : Nat} (steps : List Nat) (x : Nat) (clear : ClearLane w l x) :
    ClearLane w l (steps.foldl (foldStage w) x) := by
  induction steps generalizing x with
  | nil => exact clear
  | cons n ns ih => exact ih _ (clear_fold_stage clear n)

theorem folded_bit_false {w l x : Nat} (clear : ClearLane w l x) :
    (folded w x).testBit l = false := by
  have h := clear_fold_list (w := w) (l := l) [128,64,32,16,8,4,2,1] x clear 0
  have hn : (folded w x).testBit l ≠ true := by simpa [folded] using h
  cases eq : (folded w x).testBit l with
  | false => rfl
  | true => exact False.elim (hn eq)

theorem plane_mask {w l x : Nat} {c : Nat → Bool} {v : Bool}
    (good : PlaneSound w l c x v) (mask : Nat) : PlaneSound w l c (x &&& mask) v := by
  intro p hit
  rw [Nat.testBit_and, Bool.and_eq_true] at hit
  exact good p hit.1

def round (w : Nat) (broadcast : Nat → Nat) (s : State) : State :=
  let blue := s.blue ||| redPass w s.red 108 0
  let found := bluePass w blue 15 (s.red &&& blue) 0
  let red := s.red ||| found.2
  let active := removeBits s.alive (folded w (found.1 ||| (red &&& blue)))
  ⟨red &&& broadcast active, blue &&& broadcast active, active⟩

theorem round_realizes {w l : Nat} {c : Nat → Bool} (hl : l < w)
    (noRed : NoRedTriples c) (noBlue : NoBlueRuns c) (broadcast : Nat → Nat)
    (s : State) (good : Realizes w l c s) : Realizes w l c (round w broadcast s) := by
  obtain ⟨hr,hb,ha⟩ := good
  obtain ⟨hr',hb',hc⟩ := sweep_sound hl hr hb noRed noBlue
  refine ⟨plane_mask hr' _, plane_mask hb' _, ?_⟩
  apply (removeBits_bit _ _ _).2
  exact ⟨ha,folded_bit_false hc⟩

def run (w : Nat) (broadcast : Nat → Nat) : Nat → State → State
  | 0, s => s
  | fuel+1, s => run w broadcast fuel (round w broadcast s)

theorem run_realizes {w l : Nat} {c : Nat → Bool} (hl : l < w)
    (noRed : NoRedTriples c) (noBlue : NoBlueRuns c) (broadcast : Nat → Nat)
    (fuel : Nat) (s : State) (good : Realizes w l c s) :
    Realizes w l c (run w broadcast fuel s) := by
  induction fuel generalizing s with
  | zero => exact good
  | succ fuel ih => exact ih _ (round_realizes hl noRed noBlue broadcast s good)

theorem reject_zero {w l : Nat} {c : Nat → Bool} (hl : l < w)
    (noRed : NoRedTriples c) (noBlue : NoBlueRuns c) (broadcast : Nat → Nat)
    (fuel : Nat) (s : State) (dead : (run w broadcast fuel s).alive = 0) :
    ¬ Realizes w l c s := by
  intro good
  have survived := (run_realizes hl noRed noBlue broadcast fuel s good).2.2
  simp [dead] at survived

end Green14Packed.Sweep.Iteration
