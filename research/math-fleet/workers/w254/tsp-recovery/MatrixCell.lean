import Paths

namespace OMA.TspRecovery
open OMA.S_mo_515627

def machineEffective (s : Registers) (w : Nat → Nat → ℝ) (x y : Nat) : ℝ :=
  if s.natReg 20 ≤ s.natReg 1 then undirected w x y else
    undirected w x y - undirected w (s.natReg 3) x - undirected w (s.natReg 3) y

def machineCell (s : Registers) (w : Nat → Nat → ℝ) : ℝ :=
  let x := s.natReg 10
  let y := s.natReg (s.natReg 4+s.natReg 8)
  let e := machineEffective s w
  if s.natReg 19 ≤ s.natReg 1 then
    let v := e x y - e (s.natReg 16) x - e (s.natReg 16) y
    (v + (if x=s.natReg 15 then s.realReg 6 else 0)) +
      (if y=s.natReg 15 then s.realReg 6 else 0)
  else e x y

def CellFinished (s t : Registers) (w : Nat → Nat → ℝ) : Prop :=
  t.pc = 48 ∧ t.natReg 8 = s.natReg 8 + s.natReg 2 ∧
  t.query = Function.update s.query (s.natReg 7,s.natReg 8) (machineCell s w) ∧
  (∀ r, r≠8 → r≠9 → r≠11 → t.natReg r=s.natReg r) ∧
  (∀ r, r<8 → t.realReg r=s.realReg r)

def DidCell (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) : Prop :=
  ∃ k ≤ 32, ∃ t, W254.Exec (program tour) w o limit k s t ∧ CellFinished s t w

private theorem pcLtOfChecked (pcs : List Nat) (h : pcs.all (fun i => decide (i<217))=true) :
    ∀ i∈pcs, i<217 := fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_0_xx_xx (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : ¬ s.natReg 19 ≤ s.natReg 1)
    : DidCell tour w o limit s := by
  let pcs : List Nat := [49,50,51,52,57,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_lt_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_lt_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_lt_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_eq_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,74,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_eq_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,74,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_eq_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,74,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_gt_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_gt_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_gt_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_0_xx_xx (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : ¬ s.natReg 19 ≤ s.natReg 1)
    : DidCell tour w o limit s := by
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_lt_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_lt_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_lt_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_eq_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_eq_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_eq_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_gt_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_gt_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_gt_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all (disch := omega) [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

theorem matrix_cell (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=49) (base : 32 ≤ s.natReg 4) : DidCell tour w o limit s := by
  have addr : s.natReg 4+s.natReg 8 ≠ 9 := by omega
  by_cases mode : s.natReg 20 ≤ s.natReg 1
  · by_cases pinning : s.natReg 19 ≤ s.natReg 1
    · rcases Nat.lt_trichotomy (s.natReg 10) (s.natReg 15) with left | left | left
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_0_1_lt_lt tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_lt_eq tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_lt_gt tour w o limit s pc addr mode pinning left right
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_0_1_eq_lt tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_eq_eq tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_eq_gt tour w o limit s pc addr mode pinning left right
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_0_1_gt_lt tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_gt_eq tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_gt_gt tour w o limit s pc addr mode pinning left right
    · exact cell_0_0_xx_xx tour w o limit s pc addr mode pinning
  · by_cases pinning : s.natReg 19 ≤ s.natReg 1
    · rcases Nat.lt_trichotomy (s.natReg 10) (s.natReg 15) with left | left | left
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_1_1_lt_lt tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_lt_eq tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_lt_gt tour w o limit s pc addr mode pinning left right
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_1_1_eq_lt tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_eq_eq tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_eq_gt tour w o limit s pc addr mode pinning left right
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_1_1_gt_lt tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_gt_eq tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_gt_gt tour w o limit s pc addr mode pinning left right
    · exact cell_1_0_xx_xx tour w o limit s pc addr mode pinning

end OMA.TspRecovery
