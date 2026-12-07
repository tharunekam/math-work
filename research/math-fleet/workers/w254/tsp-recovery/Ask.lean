import Paths

namespace OMA.TspRecovery
open OMA.S_mo_515627

def answerPair (o : EdgeOracle) (limit : Nat) (s : Registers) : Nat × Nat :=
  o (min limit (s.natReg 6)) (fun i j => s.query (i,j))

def answerLabel (s : Registers) (idx : Nat) : Nat := s.natReg (s.natReg 4+idx)

def selectedIndex (o : EdgeOracle) (limit : Nat) (s : Registers) : Nat :=
  let ans := answerPair o limit s
  if s.natReg 19 ≤ s.natReg 1 ∧ answerLabel s ans.1=s.natReg 15 then ans.2 else ans.1

def AskFinished (o : EdgeOracle) (limit : Nat) (s t : Registers) : Prop :=
  t.pc=99 ∧ t.natReg 14=selectedIndex o limit s ∧
  t.natReg 16=answerLabel s (selectedIndex o limit s) ∧
  t.natReg 15=(if s.natReg 19 ≤ s.natReg 1 then s.natReg 15 else answerLabel s (answerPair o limit s).2) ∧
  t.natReg 19=0 ∧ t.realReg=s.realReg ∧ t.query=s.query ∧
  (∀ r, r≠9 → r≠10 → r≠11 → r≠12 → r≠13 → r≠14 → r≠15 → r≠16 → r≠19 → t.natReg r=s.natReg r)

def DidAsk (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) : Prop :=
  ∃ k ≤ 13, ∃ t, W254.Exec (program tour) w o limit k s t ∧ AskFinished o limit s t

private theorem askBounds (pcs : List Nat) (h : pcs.all (fun i => decide (i<217))=true) :
    ∀ i∈pcs, i<217 := fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

attribute [local simp] aligned follow advance Function.update answerPair answerLabel selectedIndex

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem ask_first (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0)
    (flag : ¬ s.natReg 19 ≤ s.natReg 1) : DidAsk tour w o limit s := by
  have addr_1_9 : s.natReg 4+(answerPair o limit s).1 ≠ 9 := by omega
  have addr_1_10 : s.natReg 4+(answerPair o limit s).1 ≠ 10 := by omega
  have addr_1_12 : s.natReg 4+(answerPair o limit s).1 ≠ 12 := by omega
  have addr_1_13 : s.natReg 4+(answerPair o limit s).1 ≠ 13 := by omega
  have addr_2_9 : s.natReg 4+(answerPair o limit s).2 ≠ 9 := by omega
  have addr_2_10 : s.natReg 4+(answerPair o limit s).2 ≠ 10 := by omega
  have addr_2_12 : s.natReg 4+(answerPair o limit s).2 ≠ 12 := by omega
  have addr_2_13 : s.natReg 4+(answerPair o limit s).2 ≠ 13 := by omega
  let pcs : List Nat := [83,84,85,86,87,88,89,90,91,97,98]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (askBounds pcs (by decide))
    simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro r h1 h2 h3 h4 h5 h6 h7 h8 h9; simp_all [pcs]) | (simp_all [pcs])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem ask_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0)
    (flag : s.natReg 19 ≤ s.natReg 1) (cmp : answerLabel s (answerPair o limit s).1 < s.natReg 15) : DidAsk tour w o limit s := by
  have zeroFlag : s.natReg 19=0 := by omega
  have addr_1_9 : s.natReg 4+(answerPair o limit s).1 ≠ 9 := by omega
  have addr_1_10 : s.natReg 4+(answerPair o limit s).1 ≠ 10 := by omega
  have addr_1_12 : s.natReg 4+(answerPair o limit s).1 ≠ 12 := by omega
  have addr_1_13 : s.natReg 4+(answerPair o limit s).1 ≠ 13 := by omega
  have addr_2_9 : s.natReg 4+(answerPair o limit s).2 ≠ 9 := by omega
  have addr_2_10 : s.natReg 4+(answerPair o limit s).2 ≠ 10 := by omega
  have addr_2_12 : s.natReg 4+(answerPair o limit s).2 ≠ 12 := by omega
  have addr_2_13 : s.natReg 4+(answerPair o limit s).2 ≠ 13 := by omega
  have : answerLabel s (answerPair o limit s).1 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ answerLabel s (answerPair o limit s).1 := by omega
  have : answerLabel s (answerPair o limit s).1 ≠ s.natReg 15 := by omega
  let pcs : List Nat := [83,84,85,86,87,88,92,93,97,98]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (askBounds pcs (by decide))
    simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro r h1 h2 h3 h4 h5 h6 h7 h8 h9; simp_all [pcs]) | (simp_all [pcs])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem ask_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0)
    (flag : s.natReg 19 ≤ s.natReg 1) (cmp : answerLabel s (answerPair o limit s).1 = s.natReg 15) : DidAsk tour w o limit s := by
  have zeroFlag : s.natReg 19=0 := by omega
  have addr_1_9 : s.natReg 4+(answerPair o limit s).1 ≠ 9 := by omega
  have addr_1_10 : s.natReg 4+(answerPair o limit s).1 ≠ 10 := by omega
  have addr_1_12 : s.natReg 4+(answerPair o limit s).1 ≠ 12 := by omega
  have addr_1_13 : s.natReg 4+(answerPair o limit s).1 ≠ 13 := by omega
  have addr_2_9 : s.natReg 4+(answerPair o limit s).2 ≠ 9 := by omega
  have addr_2_10 : s.natReg 4+(answerPair o limit s).2 ≠ 10 := by omega
  have addr_2_12 : s.natReg 4+(answerPair o limit s).2 ≠ 12 := by omega
  have addr_2_13 : s.natReg 4+(answerPair o limit s).2 ≠ 13 := by omega
  have : answerLabel s (answerPair o limit s).1 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ answerLabel s (answerPair o limit s).1 := by omega
  let pcs : List Nat := [83,84,85,86,87,88,92,93,94,95,96]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (askBounds pcs (by decide))
    simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro r h1 h2 h3 h4 h5 h6 h7 h8 h9; simp_all [pcs]) | (simp_all [pcs])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem ask_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0)
    (flag : s.natReg 19 ≤ s.natReg 1) (cmp : answerLabel s (answerPair o limit s).1 > s.natReg 15) : DidAsk tour w o limit s := by
  have zeroFlag : s.natReg 19=0 := by omega
  have addr_1_9 : s.natReg 4+(answerPair o limit s).1 ≠ 9 := by omega
  have addr_1_10 : s.natReg 4+(answerPair o limit s).1 ≠ 10 := by omega
  have addr_1_12 : s.natReg 4+(answerPair o limit s).1 ≠ 12 := by omega
  have addr_1_13 : s.natReg 4+(answerPair o limit s).1 ≠ 13 := by omega
  have addr_2_9 : s.natReg 4+(answerPair o limit s).2 ≠ 9 := by omega
  have addr_2_10 : s.natReg 4+(answerPair o limit s).2 ≠ 10 := by omega
  have addr_2_12 : s.natReg 4+(answerPair o limit s).2 ≠ 12 := by omega
  have addr_2_13 : s.natReg 4+(answerPair o limit s).2 ≠ 13 := by omega
  have : ¬ answerLabel s (answerPair o limit s).1 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ answerLabel s (answerPair o limit s).1 := by omega
  have : answerLabel s (answerPair o limit s).1 ≠ s.natReg 15 := by omega
  let pcs : List Nat := [83,84,85,86,87,88,92,97,98]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (askBounds pcs (by decide))
    simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro r h1 h2 h3 h4 h5 h6 h7 h8 h9; simp_all [pcs]) | (simp_all [pcs])

theorem ask_select (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0) :
    DidAsk tour w o limit s := by
  by_cases pin : s.natReg 19 ≤ s.natReg 1
  · rcases Nat.lt_trichotomy (answerLabel s (answerPair o limit s).1) (s.natReg 15) with h | h | h
    · exact ask_lt tour w o limit s pc base zero pin h
    · exact ask_eq tour w o limit s pc base zero pin h
    · exact ask_gt tour w o limit s pc base zero pin h
  · exact ask_first tour w o limit s pc base zero pin

end OMA.TspRecovery
