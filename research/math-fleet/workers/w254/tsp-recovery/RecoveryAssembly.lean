import BlockBudget
import Header
import EffectiveResult

namespace OMA.TspRecovery
open OMA.S_mo_515627

def goalFor (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (xs : List Nat) : Prop :=
  if tour then admissibleTour n w xs else admissiblePath n w xs

def outputOrder (n : Nat) (s : Registers) : List Nat := (List.range n).map s.natReg

/-- The physical machine obligation uses the clipped input supplied by the statement and the
exact output order at the first halt address. The same cap restricts every oracle call. -/
def FinishedTrace (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle) : Prop :=
  ∃ (ticks : Nat) (done : Registers),
    W254.Exec (program tour) (inputWeight n w) o ((n+1)^7) ticks (initialRegisters n) done ∧
    ticks≤W254.programBound n ∧ done.pc=217 ∧
    goalFor tour n (effectiveWeight n w) (outputOrder n done)

def AllFinished (tour : Bool) : Prop :=
  ∀ o, validEndpoints o → ∀ n, 3≤n → ∀ w, FinishedTrace tour n w o

theorem goalFor_public (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (xs : List Nat) :
    goalFor tour n (effectiveWeight n w) xs ↔ goalFor tour n (undirected w) xs := by
  cases tour with
  | false => exact effectivePath_iff n w xs
  | true => exact effectiveTour_iff n w xs

theorem recovery_of_finished (tour : Bool) (allDone : AllFinished tour) :
    recovery validEndpoints (goalFor tour) := by
  refine ⟨program tour,7,?_⟩
  intro o valid n hn w
  obtain ⟨ticks,done,trace,budget,pc,result⟩ := allDone o valid n hn w
  have beyond : (program tour).length≤done.pc := by rw [program_length,pc] <;> decide
  have raw := W254.exec_run_at_end trace (Nat.le_trans budget (W254.programBound_le_cap n hn)) beyond
  change (program tour)[(run (program tour) (inputWeight n w) o ((n+1)^7) ((n+1)^7)
    (initialRegisters n)).pc]?=none ∧ goalFor tour n (undirected w) (outputOrder n
      (run (program tour) (inputWeight n w) o ((n+1)^7) ((n+1)^7) (initialRegisters n)))
  rw [raw]
  exact ⟨List.getElem?_eq_none beyond,(goalFor_public tour n w _).mp result⟩

theorem recovery_from_traces (paths : endpointStep → AllFinished false)
    (cycles : endpointStep → cycleFromPath → AllFinished true) :
    endpointStep → recovery validEndpoints admissiblePath ∧
      (cycleFromPath → recovery validEndpoints admissibleTour) :=
  fun hp => ⟨recovery_of_finished false (paths hp),
    fun hc => recovery_of_finished true (cycles hp hc)⟩

#print axioms recovery_of_finished
#print axioms recovery_from_traces
end OMA.TspRecovery
