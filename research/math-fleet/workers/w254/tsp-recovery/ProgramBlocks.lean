import Program
import Forward
import MachineAdapter

namespace W254
open OMA.S_mo_515627 OMA.TspRecovery

def nextPC (p : Nat) : Instruction → List Nat
  | .branchN _ _ yes no | .branchR _ _ yes no => [yes,no]
  | _ => [p+1]

private theorem jump_legal (p : Prop) [Decidable p] (yes no : Nat) :
    (if p then yes else no) ∈ [yes,no] := by
  by_cases h : p <;> simp [h]

theorem advance_pc_legal (c : Instruction) (s : Registers)
    (w : Nat → Nat → ℝ) (oracle : EdgeOracle) (limit : Nat) :
    (advance c s w oracle limit).pc ∈ nextPC s.pc c := by
  cases c <;> first | exact List.Mem.head _ | apply jump_legal

abbrev Interval := Nat × Nat × List Nat

/-- Each triple records an inclusive interval and its possible exit addresses. -/
def programIntervals : List Interval :=
  [(0,19,[20]), (20,20,[21,26]), (21,25,[20]), (26,26,[27]),
   (27,27,[28,37]), (28,28,[29]), (29,29,[30,35]), (30,34,[29]),
   (35,36,[27]), (37,38,[39]), (39,39,[40,109]), (40,43,[44]),
   (44,44,[45,83]), (45,47,[48]), (48,48,[49,81]), (49,80,[48]),
   (81,82,[44]), (83,108,[39]), (109,113,[114]), (114,114,[115,120]),
   (115,119,[114]), (120,216,[217])]

def intervalValid (prog : List Instruction) (row : Interval) : Bool :=
  forwardCheck prog nextPC row.1 row.2.1 row.2.2

theorem allIntervalsValid (tour : Bool) :
    programIntervals.all (intervalValid (program tour)) = true := by
  cases tour <;> decide

/-- From any instruction within a listed block, every choice of weights and oracle
returns to a listed exit after at most the remaining length of that block. -/
theorem runInterval (tour : Bool) {lo hi : Nat} {exits : List Nat}
    (listed : (lo,hi,exits)∈programIntervals) (s : Registers) (w : Nat → Nat → ℝ)
    (oracle : EdgeOracle) (limit : Nat) (low : lo≤s.pc) (high : s.pc≤hi) :
    ∃ k t, Exec (program tour) w oracle limit k s t ∧ k≤hi+1-s.pc ∧ t.pc∈exits :=
  forwardTrace (fun c s => advance_pc_legal c s w oracle limit)
    (List.all_eq_true.mp (allIntervalsValid tour) (lo,hi,exits) listed) s low high

#print axioms allIntervalsValid
#print axioms runInterval
end W254
