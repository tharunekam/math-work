import OMAStatements.S_mo_515627
import Execution

namespace W254

open OMA.S_mo_515627

abbrev Exec (prog : List Instruction) (w : Nat → Nat → ℝ) (oracle : EdgeOracle) (limit : Nat) :=
  Steps prog Registers.pc (fun c s => advance c s w oracle limit)

theorem run_eq_evaluate (prog : List Instruction) (w : Nat → Nat → ℝ)
    (oracle : EdgeOracle) (limit fuel : Nat) (s : Registers) :
    run prog w oracle limit fuel s =
      evaluate prog Registers.pc (fun c s => advance c s w oracle limit) fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases fetch : prog[s.pc]? with
    | none => simp only [run,evaluate,fetch]
    | some c => simpa only [run,evaluate,fetch] using ih (advance c s w oracle limit)

variable {prog : List Instruction} {w : Nat → Nat → ℝ} {oracle : EdgeOracle} {limit : Nat}

theorem exec_run_halted {s t : Registers} {ticks fuel : Nat} (trace : Exec prog w oracle limit ticks s t)
    (budget : ticks ≤ fuel) (halt : prog[t.pc]?=none) : run prog w oracle limit fuel s=t := by
  rw [run_eq_evaluate]
  exact trace.eval_halted budget halt

theorem exec_run_at_end {s t : Registers} {ticks fuel : Nat} (trace : Exec prog w oracle limit ticks s t)
    (budget : ticks ≤ fuel) (atEnd : prog.length ≤ t.pc) : run prog w oracle limit fuel s=t :=
  exec_run_halted trace budget (List.getElem?_eq_none atEnd)

theorem FitsAt.exec_single {base i : Nat} {block : List Instruction} {c : Instruction}
    (fits : FitsAt prog base block) {s : Registers} (address : s.pc=base+i) (hit : block[i]?=some c) :
    Exec prog w oracle limit 1 s (advance c s w oracle limit) :=
  Steps.single (address ▸ fits.fetch hit)

/-- Shift absolute jump targets when inserting a locally addressed program into a larger one. -/
def relocate (base : Nat) : Instruction → Instruction
  | .branchN a b yes no => .branchN a b (base+yes) (base+no)
  | .branchR a b yes no => .branchR a b (base+yes) (base+no)
  | c => c

def shiftPC (base : Nat) (s : Registers) : Registers := {s with pc := base+s.pc}

private theorem offset_ite (p : Prop) [Decidable p] (base yes no : Nat) :
    (if p then base+yes else base+no)=base+(if p then yes else no) := by
  by_cases h : p <;> simp [h]

theorem advance_relocated (base : Nat) (c : Instruction) (s : Registers)
    (w : Nat → Nat → ℝ) (oracle : EdgeOracle) (limit : Nat) :
    advance (relocate base c) (shiftPC base s) w oracle limit =
      shiftPC base (advance c s w oracle limit) := by
  cases s with
  | mk p nr rr table =>
    cases c <;> try rfl
    case branchN a b yes no =>
      exact congrArg (fun addr => Registers.mk addr nr rr table) (offset_ite (nr a≤nr b) base yes no)
    case branchR a b yes no =>
      exact congrArg (fun addr => Registers.mk addr nr rr table) (offset_ite (rr a≤rr b) base yes no)

theorem exec_relocate {block : List Instruction} {base ticks : Nat} {s t : Registers}
    (fits : FitsAt prog base (block.map (relocate base))) (trace : Exec block w oracle limit ticks s t) :
    Exec prog w oracle limit ticks (shiftPC base s) (shiftPC base t) := by
  apply Steps.embed (relocate base) (shiftPC base) _ _ trace
  · intro s c hit
    change prog[base+s.pc]? = some (relocate base c)
    exact fits.fetch (by simp only [List.getElem?_map,hit,Option.map_some])
  · intro c s
    exact advance_relocated base c s w oracle limit

#print axioms exec_run_at_end
#print axioms FitsAt.exec_single
#print axioms advance_relocated
#print axioms exec_relocate

end W254
