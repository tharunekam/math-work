import Header

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- The first i live slots hold their original labels. All later output cells retain their input value. -/
structure InitPrefix (start : Registers) (base m i : Nat) (s : Registers) : Prop where
  pc : s.pc=20
  counter : s.natReg 7=i
  realCount : s.realReg 3=(i : ℝ)
  controls : ∀ a, a<base → a≠7 → a≠9 → s.natReg a=start.natReg a
  labels : ∀ k, k<i → s.natReg (base+k)=k
  output : ∀ a, base+m≤a → s.natReg a=start.natReg a
  realControls : ∀ a, a≠3 → s.realReg a=start.realReg a
  query : s.query=start.query

private theorem init_one (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    {start s : Registers} {base m i : Nat} (large : 32≤base)
    (baseReg : start.natReg 4=base) (sizeReg : start.natReg 6=m)
    (oneReg : start.natReg 2=1) (realUnit : start.realReg 1=1)
    (old : InitPrefix start base m i s) (more : i < m) :
    ∃ t, W254.Exec (program tour) w o limit 6 s t ∧ InitPrefix start base m (i+1) t := by
  have hb : s.natReg 4=base := (old.controls 4 (by omega) (by decide) (by decide)).trans baseReg
  have hm : s.natReg 6=m := (old.controls 6 (by omega) (by decide) (by decide)).trans sizeReg
  have hu : s.natReg 2=1 := (old.controls 2 (by omega) (by decide) (by decide)).trans oneReg
  have hr : s.realReg 1=1 := (old.realControls 1 (by decide)).trans realUnit
  let pcs : List Nat := [20,21,22,23,24,25]
  let t := follow tour w o limit pcs s
  refine ⟨t,follow_sound tour w o limit pcs s (by decide) (by
    simp (disch := omega) [pcs,aligned,advance,Function.update,old.pc,hb,hm,hu,old.counter] <;> omega),?_⟩
  constructor
  · simp (disch := omega) [t,pcs,follow,advance]
  · simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb,hu] <;> omega
  · simp (disch := omega) [t,pcs,follow,advance,Function.update,old.realCount,hr]
  · intro a ha h7 h9
    have h := old.controls a ha h7 h9
    simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb,h7,h9,h] <;> omega
  · intro k hk
    by_cases eq : k=i
    · subst k
      simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb] <;> omega
    · have prior := old.labels k (by omega)
      have n7 : base+k ≠ 7 := by omega
      have n9 : base+k ≠ 9 := by omega
      simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb,prior,n7,n9,eq]
  · intro a high
    have prior := old.output a high
    have n7 : a ≠ 7 := by omega
    have n9 : a ≠ 9 := by omega
    have fresh : a ≠ base+i := by omega
    simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb,prior,n7,n9,fresh]
  · intro a h
    simp [t,pcs,follow,advance,Function.update,h,old.realControls a h]
  · exact old.query

theorem initialize_array (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (start : Registers) (base m : Nat) (large : 32≤base) (pc : start.pc=20)
    (baseReg : start.natReg 4=base) (sizeReg : start.natReg 6=m) (oneReg : start.natReg 2=1)
    (realUnit : start.realReg 1=1) (counter : start.natReg 7=0) (zero : start.realReg 3=0) :
    ∃ t, W254.Exec (program tour) w o limit (6*m+1) start {t with pc:=26} ∧
      InitPrefix start base m m t := by
  have rounds : ∀ i, i ≤ m → ∃ t, W254.Exec (program tour) w o limit (6*i) start t ∧
      InitPrefix start base m i t := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨start,.zero _,⟨pc,counter,by simpa using zero,fun _ _ _ _ => rfl,
        fun _ h => by omega,fun _ _ => rfl,fun _ _ => rfl,rfl⟩⟩
    | succ i ih =>
      intro le
      obtain ⟨s,first,old⟩ := ih (by omega)
      obtain ⟨t,next,new⟩ := init_one tour w o limit large baseReg sizeReg oneReg realUnit old (by omega)
      exact ⟨t,by simpa only [Nat.mul_succ] using first.trans next,new⟩
  obtain ⟨t,first,full⟩ := rounds m (Nat.le_refl _)
  have hm : t.natReg 6=m := (full.controls 6 (by omega) (by decide) (by decide)).trans sizeReg
  have hit : (program tour)[t.pc]?=some (.branchN 6 7 26 21) := by rw [full.pc]; rfl
  have step := W254.Steps.single (prog:=program tour) (pc:=Registers.pc) (s:=t)
    (step:=fun c s => advance c s w o limit) hit
  have move : advance (.branchN 6 7 26 21) t w o limit={t with pc:=26} := by
    simp [advance,hm,full.counter]
  rw [move] at step
  exact ⟨t,first.trans step,full⟩

#print axioms initialize_array
end OMA.TspRecovery
