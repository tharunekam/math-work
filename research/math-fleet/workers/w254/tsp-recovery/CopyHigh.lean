import Paths
import CopyLow

namespace OMA.TspRecovery
open OMA.S_mo_515627

private theorem highBounds (pcs : List Nat) (ok : pcs.all (fun i => decide (i<217))=true) :
    ∀ i∈pcs, i<217 := fun i hi => of_decide_eq_true (List.all_eq_true.mp ok i hi)

attribute [local simp] aligned follow advance Function.update

def HighSetup (s : Registers) : Prop :=
  s.natReg 1=0 ∧ s.natReg 2=1 ∧ s.natReg 21=32 ∧ 32 ≤ s.natReg 5 ∧ s.natReg 7 ≤ s.natReg 5

def HighPost (s t : Registers) : Prop :=
  t.pc=120 ∧ t.natReg 1=0 ∧ t.natReg 5=s.natReg 5 ∧
  ∀ r, 32≤r → t.natReg r = if r < s.natReg 7 then s.natReg (s.natReg 5+r) else s.natReg r

def HighSingle (s t : Registers) : Prop :=
  t.pc=114 ∧ t.natReg 7=s.natReg 7-1 ∧ t.natReg 1=0 ∧ t.natReg 2=1 ∧
  t.natReg 21=32 ∧ t.natReg 5=s.natReg 5 ∧
  ∀ r, 32≤r → t.natReg r =
    if r=s.natReg 7-1 then s.natReg (s.natReg 5+(s.natReg 7-1)) else s.natReg r

set_option maxRecDepth 8000 in
theorem copy_high_step (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=114) (setup : HighSetup s) (large : 32 < s.natReg 7) :
    ∃ t, W254.Exec (program tour) w o limit 6 s t ∧ HighSingle s t := by
  obtain ⟨zero,one,cut,base,separated⟩ := setup
  have guard : ¬ s.natReg 7≤32 := by omega
  have d1 : s.natReg 7-1 ≠ 1 := by omega
  have n1 : 1 ≠ s.natReg 7-1 := by omega
  have a1 : s.natReg 5+(s.natReg 7-1) ≠ 1 := by omega
  have d2 : s.natReg 7-1 ≠ 2 := by omega
  have n2 : 2 ≠ s.natReg 7-1 := by omega
  have a2 : s.natReg 5+(s.natReg 7-1) ≠ 2 := by omega
  have d5 : s.natReg 7-1 ≠ 5 := by omega
  have n5 : 5 ≠ s.natReg 7-1 := by omega
  have a5 : s.natReg 5+(s.natReg 7-1) ≠ 5 := by omega
  have d7 : s.natReg 7-1 ≠ 7 := by omega
  have n7 : 7 ≠ s.natReg 7-1 := by omega
  have a7 : s.natReg 5+(s.natReg 7-1) ≠ 7 := by omega
  have d9 : s.natReg 7-1 ≠ 9 := by omega
  have n9 : 9 ≠ s.natReg 7-1 := by omega
  have a9 : s.natReg 5+(s.natReg 7-1) ≠ 9 := by omega
  have d17 : s.natReg 7-1 ≠ 17 := by omega
  have n17 : 17 ≠ s.natReg 7-1 := by omega
  have a17 : s.natReg 5+(s.natReg 7-1) ≠ 17 := by omega
  have d21 : s.natReg 7-1 ≠ 21 := by omega
  have n21 : 21 ≠ s.natReg 7-1 := by omega
  have a21 : s.natReg 5+(s.natReg 7-1) ≠ 21 := by omega
  let pcs : List Nat := [114,115,116,117,118,119]
  refine ⟨follow tour w o limit pcs s,follow_sound _ _ _ _ pcs _ (highBounds pcs (by decide)) ?_,?_⟩
  · simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | (intro r hr
         have h7 : r≠7 := by omega
         have h9 : r≠9 := by omega
         have h17 : r≠17 := by omega
         simp_all [pcs])
      | (simp_all [pcs])

theorem copy_high_loop (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=114) (setup : HighSetup s) :
    ∃ k ≤ 6*s.natReg 7+1, ∃ t, W254.Exec (program tour) w o limit k s t ∧ HighPost s t := by
  by_cases small : s.natReg 7≤32
  · obtain ⟨zero,one,cut,base,separated⟩ := setup
    let t := advance (.branchN 7 21 120 115) s w o limit
    have hit : (program tour)[s.pc]?=some (.branchN 7 21 120 115) := by
      rw [pc]
      rfl
    refine ⟨1,by omega,t,W254.Steps.single hit,?_,zero,rfl,?_⟩
    · simp [t,advance,cut,small]
    · intro r hr
      have ge : ¬r < s.natReg 7 := by omega
      simp [t,advance,ge]
  · have large : 32 < s.natReg 7 := by omega
    obtain ⟨u,first,upc,dec,zero,one,cut,B,copy⟩ := copy_high_step tour w o limit s pc setup large
    have usetup : HighSetup u :=
      ⟨zero,one,cut,by rw [B]; exact setup.2.2.2.1,by rw [dec,B]; exact Nat.le_trans (Nat.sub_le ..) setup.2.2.2.2⟩
    obtain ⟨k,kbound,t,rest,hpc,zeroT,baseT,post⟩ := copy_high_loop tour w o limit u upc usetup
    refine ⟨6+k,by omega,t,first.trans rest,hpc,zeroT,baseT.trans B,?_⟩
    intro r hr
    rw [post r hr,dec,B]
    by_cases before : r < s.natReg 7-1
    · have smaller : r < s.natReg 7 := by omega
      have addr := copy (s.natReg 5+r) (by omega)
      have distinct : s.natReg 5+r ≠ s.natReg 7-1 := by have := setup.2.2.2.2; omega
      simp only [if_pos before,if_pos smaller,if_neg distinct] at addr ⊢
      exact addr
    · rw [if_neg before,copy r hr]
      by_cases last : r=s.natReg 7-1
      · subst r
        have lt : s.natReg 7-1 < s.natReg 7 := by omega
        simp [lt]
      · have ge : ¬ r < s.natReg 7 := by omega
        simp [last,ge]
termination_by s.natReg 7
decreasing_by omega

theorem copy_to_halt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=114) (setup : HighSetup s) :
    ∃ k ≤ 6*s.natReg 7+98, ∃ t, W254.Exec (program tour) w o limit k s t ∧ t.pc=217 ∧
      ∀ i, i < s.natReg 7 → t.natReg i=s.natReg (s.natReg 5+i) := by
  obtain ⟨k,hk,u,first,upc,zero,B,stable⟩ := copy_high_loop tour w o limit s pc setup
  obtain ⟨t,second,halt,low,high⟩ := CopyLow.copy_low tour u w o limit upc zero (by rw [B]; exact setup.2.2.2.1)
  refine ⟨k+97,by omega,t,first.trans second,halt,?_⟩
  intro i hi
  by_cases lt : i<32
  · rw [low i lt,B]
    have beyond : ¬ s.natReg 5+i < s.natReg 7 := by have := setup.2.2.2.2; omega
    simpa [beyond] using stable (s.natReg 5+i) (by have := setup.2.2.2.1; omega)
  · have ge : 32 ≤ i := by omega
    simpa [high i ge,hi] using stable i ge

end OMA.TspRecovery
