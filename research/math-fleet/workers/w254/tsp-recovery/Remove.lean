import Paths

namespace OMA.TspRecovery
open OMA.S_mo_515627

def RemoveFinished (s t : Registers) : Prop :=
  let out := s.natReg 5 + s.natReg 18
  let slot := s.natReg 4 + s.natReg 14
  let last := s.natReg 4 + (s.natReg 6-1)
  t.pc=39 ∧ t.natReg 6=s.natReg 6-1 ∧ t.natReg 18=s.natReg 18+1 ∧
  t.realReg 3 = s.realReg 3 - s.realReg 1 ∧ t.query=s.query ∧
  (∀ r, r≠3 → t.realReg r=s.realReg r) ∧
  (∀ r, r<32 → r≠6 → r≠9 → r≠17 → r≠18 → t.natReg r=s.natReg r) ∧
  (∀ r, 32≤r → t.natReg r =
    if r=slot then s.natReg last else if r=out then s.natReg 16 else s.natReg r)

attribute [local simp] aligned follow advance Function.update

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem remove_selected (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) (s : Registers) (pc : s.pc=99) (one : s.natReg 2=1)
    (active : 32 ≤ s.natReg 4) (output : 32 ≤ s.natReg 5)
    (separate : s.natReg 4+(s.natReg 6-1) ≠ s.natReg 5+s.natReg 18) :
    ∃ t, W254.Exec (program tour) w o limit 10 s t ∧ RemoveFinished s t := by
  have out_1 : s.natReg 5+s.natReg 18 ≠ 1 := by omega
  have reg1NEout : 1 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_2 : s.natReg 5+s.natReg 18 ≠ 2 := by omega
  have reg2NEout : 2 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_4 : s.natReg 5+s.natReg 18 ≠ 4 := by omega
  have reg4NEout : 4 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_5 : s.natReg 5+s.natReg 18 ≠ 5 := by omega
  have reg5NEout : 5 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_6 : s.natReg 5+s.natReg 18 ≠ 6 := by omega
  have reg6NEout : 6 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_9 : s.natReg 5+s.natReg 18 ≠ 9 := by omega
  have reg9NEout : 9 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_14 : s.natReg 5+s.natReg 18 ≠ 14 := by omega
  have reg14NEout : 14 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_16 : s.natReg 5+s.natReg 18 ≠ 16 := by omega
  have reg16NEout : 16 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_17 : s.natReg 5+s.natReg 18 ≠ 17 := by omega
  have reg17NEout : 17 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_18 : s.natReg 5+s.natReg 18 ≠ 18 := by omega
  have reg18NEout : 18 ≠ s.natReg 5+s.natReg 18 := by omega
  have slot_1 : s.natReg 4+s.natReg 14 ≠ 1 := by omega
  have reg1NEslot : 1 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_2 : s.natReg 4+s.natReg 14 ≠ 2 := by omega
  have reg2NEslot : 2 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_4 : s.natReg 4+s.natReg 14 ≠ 4 := by omega
  have reg4NEslot : 4 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_5 : s.natReg 4+s.natReg 14 ≠ 5 := by omega
  have reg5NEslot : 5 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_6 : s.natReg 4+s.natReg 14 ≠ 6 := by omega
  have reg6NEslot : 6 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_9 : s.natReg 4+s.natReg 14 ≠ 9 := by omega
  have reg9NEslot : 9 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_14 : s.natReg 4+s.natReg 14 ≠ 14 := by omega
  have reg14NEslot : 14 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_16 : s.natReg 4+s.natReg 14 ≠ 16 := by omega
  have reg16NEslot : 16 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_17 : s.natReg 4+s.natReg 14 ≠ 17 := by omega
  have reg17NEslot : 17 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_18 : s.natReg 4+s.natReg 14 ≠ 18 := by omega
  have reg18NEslot : 18 ≠ s.natReg 4+s.natReg 14 := by omega
  have last_1 : s.natReg 4+(s.natReg 6-1) ≠ 1 := by omega
  have reg1NElast : 1 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_2 : s.natReg 4+(s.natReg 6-1) ≠ 2 := by omega
  have reg2NElast : 2 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_4 : s.natReg 4+(s.natReg 6-1) ≠ 4 := by omega
  have reg4NElast : 4 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_5 : s.natReg 4+(s.natReg 6-1) ≠ 5 := by omega
  have reg5NElast : 5 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_6 : s.natReg 4+(s.natReg 6-1) ≠ 6 := by omega
  have reg6NElast : 6 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_9 : s.natReg 4+(s.natReg 6-1) ≠ 9 := by omega
  have reg9NElast : 9 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_14 : s.natReg 4+(s.natReg 6-1) ≠ 14 := by omega
  have reg14NElast : 14 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_16 : s.natReg 4+(s.natReg 6-1) ≠ 16 := by omega
  have reg16NElast : 16 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_17 : s.natReg 4+(s.natReg 6-1) ≠ 17 := by omega
  have reg17NElast : 17 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_18 : s.natReg 4+(s.natReg 6-1) ≠ 18 := by omega
  have reg18NElast : 18 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  let pcs : List Nat := [99,100,101,102,103,104,105,106,107,108]
  refine ⟨follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ pcs _
    · intro i hi
      simp only [pcs,List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    · simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp_all [pcs]
    · simp_all [pcs]
    · simp_all [pcs]
    · simp_all [pcs]
    · simp_all [pcs]
    · intro r h
      simp_all [pcs]
    · intro r small r6 r9 r17 r18
      have h1 : r ≠ s.natReg 4 + s.natReg 14 := by omega
      have h2 : r ≠ s.natReg 5 + s.natReg 18 := by omega
      simp_all [pcs]
    · intro r large
      have h6 : r≠6 := by omega
      have h9 : r≠9 := by omega
      have h17 : r≠17 := by omega
      have h18 : r≠18 := by omega
      simp_all [pcs]

end OMA.TspRecovery
