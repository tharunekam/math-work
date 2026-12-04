import Mathlib.Data.Fin.Basic

/-!
Synchronous scheduling of three pair games.

An orientation records which tree is active in each unfinished pair game.
A shared tree event is ready in this model precisely when that tree is active
in both incident games. These statements concern that explicit synchronous
model; they do not assert that every asynchronous construction must obey it.
-/

namespace W19TurnScheduling

structure Turns where
  ab : Bool
  ac : Bool
  bc : Bool
  deriving DecidableEq

def readyA (s : Turns) : Bool := s.ab && s.ac
def readyB (s : Turns) : Bool := !s.ab && s.bc
def readyC (s : Turns) : Bool := !s.ac && !s.bc

def hasReady (s : Turns) : Bool := readyA s || readyB s || readyC s

def readyCount (s : Turns) : ℕ :=
  (if readyA s then 1 else 0) +
  (if readyB s then 1 else 0) +
  (if readyC s then 1 else 0)

def clockwise : Turns := ⟨true, false, true⟩
def counterclockwise : Turns := ⟨false, true, false⟩

theorem deadlock_iff_two_cycles (s : Turns) :
    hasReady s = false ↔ s = clockwise ∨ s = counterclockwise := by
  rcases s with ⟨ab, ac, bc⟩
  cases ab <;> cases ac <;> cases bc <;> decide

theorem at_most_one_ready (s : Turns) : readyCount s ≤ 1 := by
  rcases s with ⟨ab, ac, bc⟩
  cases ab <;> cases ac <;> cases bc <;> decide

theorem ready_count_eq_one (s : Turns) :
    hasReady s = true ↔ readyCount s = 1 := by
  rcases s with ⟨ab, ac, bc⟩
  cases ab <;> cases ac <;> cases bc <;> decide

/- At a source, each cut reverses the corresponding incident pair's turn.
The remaining orientation records the order between the two other trees. -/

def afterACuts (bc cutAB cutAC : Bool) : Turns := ⟨!cutAB, !cutAC, bc⟩
def afterBCuts (ac cutAB cutBC : Bool) : Turns := ⟨cutAB, ac, !cutBC⟩
def afterCCuts (ab cutAC cutBC : Bool) : Turns := ⟨ab, cutAC, cutBC⟩

theorem after_A_cuts_ready_iff (bc cutAB cutAC : Bool) :
    hasReady (afterACuts bc cutAB cutAC) = true ↔
      (if bc then (cutAC = true → cutAB = true)
       else (cutAB = true → cutAC = true)) := by
  cases bc <;> cases cutAB <;> cases cutAC <;> decide

theorem after_B_cuts_ready_iff (ac cutAB cutBC : Bool) :
    hasReady (afterBCuts ac cutAB cutBC) = true ↔
      (if ac then (cutBC = true → cutAB = true)
       else (cutAB = true → cutBC = true)) := by
  cases ac <;> cases cutAB <;> cases cutBC <;> decide

theorem after_C_cuts_ready_iff (ab cutAC cutBC : Bool) :
    hasReady (afterCCuts ab cutAC cutBC) = true ↔
      (if ab then (cutBC = true → cutAC = true)
       else (cutAC = true → cutBC = true)) := by
  cases ab <;> cases cutAC <;> cases cutBC <;> decide

/- In the initial order A, B, C, A can cut AB first or both pairs.
Cutting AC first creates the directed cycle A -> B -> C -> A. -/

theorem initial_A_ready : readyA ⟨true, true, true⟩ = true := by decide

theorem later_pair_cut_creates_cycle :
    afterACuts true false true = clockwise := by decide

theorem later_pair_cut_deadlocks :
    hasReady (afterACuts true false true) = false := by decide

theorem earlier_pair_cut_preserves_readiness :
    readyB (afterACuts true true false) = true := by decide

theorem simultaneous_cuts_preserve_readiness :
    readyB (afterACuts true true true) = true := by decide

end W19TurnScheduling
