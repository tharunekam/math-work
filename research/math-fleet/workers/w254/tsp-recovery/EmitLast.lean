import CopyHigh

namespace OMA.TspRecovery
open OMA.S_mo_515627

attribute [local simp] aligned follow advance Function.update

def EmitLastPost (s t : Registers) : Prop :=
  let addr := s.natReg 5+s.natReg 18
  t.pc=114 ∧ t.natReg 7=s.natReg 0 ∧ t.natReg 5=s.natReg 5 ∧ HighSetup t ∧
  ∀ r, 32≤r → t.natReg r = if r=addr then s.natReg (s.natReg 4) else s.natReg r

theorem emit_last (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=109) (zero : s.natReg 1=0) (one : s.natReg 2=1)
    (B : 32≤s.natReg 5) (nB : s.natReg 0≤s.natReg 5) :
    ∃ t, W254.Exec (program tour) w o limit 5 s t ∧ EmitLastPost s t := by
  have reg0 : 0 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg1 : 1 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg2 : 2 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg4 : 4 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg5 : 5 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg7 : 7 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg9 : 9 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg17 : 17 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg18 : 18 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg21 : 21 ≠ s.natReg 5+s.natReg 18 := by omega
  let pcs : List Nat := [109,110,111,112,113]
  have within : ∀ i∈pcs, i<217 := by
    intro i hi
    simp only [pcs,List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  refine ⟨follow tour w o limit pcs s,follow_sound _ _ _ _ pcs _ within ?_,?_⟩
  · simp_all [pcs]
  · refine ⟨?_,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
    all_goals first
      | (intro r large
         have d7 : r≠7 := by omega
         have d9 : r≠9 := by omega
         have d17 : r≠17 := by omega
         have d21 : r≠21 := by omega
         simp_all [pcs])
      | (simp_all [pcs])

theorem final_output (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=109) (zero : s.natReg 1=0) (one : s.natReg 2=1)
    (B : 32≤s.natReg 5) (nB : s.natReg 0≤s.natReg 5) :
    ∃ k≤6*s.natReg 0+103, ∃ t, W254.Exec (program tour) w o limit k s t ∧ t.pc=217 ∧
      ∀ i, i<s.natReg 0 → t.natReg i =
        if i=s.natReg 18 then s.natReg (s.natReg 4) else s.natReg (s.natReg 5+i) := by
  obtain ⟨u,first,upc,num,base,setup,copy⟩ := emit_last tour w o limit s pc zero one B nB
  obtain ⟨k,hk,t,last,halt,out⟩ := copy_to_halt tour w o limit u upc setup
  refine ⟨5+k,by omega,t,first.trans last,halt,?_⟩
  intro i hi
  rw [out i (by omega),base,copy _ (by omega)]
  by_cases eq : i=s.natReg 18
  · subst i
    simp
  · have diff : s.natReg 5+i ≠ s.natReg 5+s.natReg 18 := by omega
    simp [eq,diff]

end OMA.TspRecovery
