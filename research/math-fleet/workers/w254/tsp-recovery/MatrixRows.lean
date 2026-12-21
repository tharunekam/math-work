import MatrixColumns
import BlockBudget

namespace OMA.TspRecovery
open OMA.S_mo_515627

structure RowInv (start : Registers) (w : Nat → Nat → ℝ) (s : Registers) : Prop where
  pc : s.pc=44
  frame : MatrixFrame start s
  count : s.natReg 7≤ start.natReg 6
  previous : ∀ a b, a < s.natReg 7 → b<start.natReg 6 → s.query (a,b)=matrixValue start w a b

theorem fill_rows (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (start s : Registers) (large : 32≤ start.natReg 4) (unit : start.natReg 2=1)
    (initial : RowInv start w s) :
    ∃ ticks t, W254.Exec (program tour) w o limit ticks s t ∧
      ticks≤(start.natReg 6-s.natReg 7)*(7+33*start.natReg 6) ∧
      RowInv start w t ∧ t.natReg 7=start.natReg 6 := by
  apply W254.Steps.bounded_loop (RowInv start w) (fun t => t.natReg 7=start.natReg 6)
    (fun t => start.natReg 6-t.natReg 7) (7+33*start.natReg 6) _ s initial
  intro z inv notDone
  have bound := inv.count
  have k := inv.frame.nat 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have one := inv.frame.nat 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have base := inv.frame.nat 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have first := matrix_row_begin tour w o limit z inv.pc (by omega) (by omega)
  let addr := z.natReg 4+z.natReg 7
  let nr := Function.update (Function.update (Function.update z.natReg 9 addr) 10 (z.natReg addr)) 8 0
  let u := {z with pc := 48, natReg := nr}
  have frame : MatrixFrame z u := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro r r7 r8 r9 r10 r11
    simp [u,nr,Function.update_of_ne r8,Function.update_of_ne r9,Function.update_of_ne r10]
  have col0 : u.natReg 8=0 := by simp [u,nr]
  have value : u.natReg 10=start.natReg (start.natReg 4+z.natReg 7) := by
    have eq := inv.frame.high addr (by dsimp [addr]; omega)
    simpa [u,nr,addr,base,Function.update] using eq
  have cinv : ColInv start w (z.natReg 7) u := by
    refine ⟨rfl, inv.frame.trans frame,?_,value,by rw [col0]; omega,?_⟩
    · simp [u,nr,Function.update]
    · intro a b ha hb h
      change z.query (a,b)=_
      unfold GridBefore at h
      rw [col0] at h
      exact inv.previous a b (by omega) hb
  obtain ⟨j,v,middle,price,done,last⟩ := fill_columns tour w o limit start u (z.natReg 7) large unit cinv
  have vk := done.frame.nat 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have vv := done.frame.nat 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have row := done.rowIndex
  have close := matrix_cols_done tour w o limit v done.pc (by omega)
  have next := matrix_row_next tour w o limit {v with pc:=81} rfl
  let t := {v with pc:=44, natReg:=Function.update v.natReg 7 (v.natReg 7+v.natReg 2)}
  have t7 : t.natReg 7=z.natReg 7+1 := by simp [t,row,vv,unit]
  have frame' : MatrixFrame v t := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro r r7 _ _ _ _
    simp [t,Function.update_of_ne r7]
  refine ⟨4+j+1+2,t,((first.trans middle).trans close).trans next,?_,⟨rfl,done.frame.trans frame',?_,?_⟩,?_⟩
  · rw [col0,Nat.sub_zero,Nat.mul_comm] at price
    omega
  · omega
  · intro a b ha hb
    apply done.previous a b (by omega) hb
    unfold GridBefore
    omega
  · omega

theorem complete_matrix (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=44) (large : 32 ≤ s.natReg 4) (one : s.natReg 2=1)
    (zero : s.natReg 7=0) :
    ∃ k t, W254.Exec (program tour) w o limit k s t ∧ k ≤ s.natReg 6*(7+33*s.natReg 6)+1 ∧
      MatrixFrame s t ∧ t.pc=83 ∧
      ∀ i j, i < s.natReg 6 → j < s.natReg 6 → t.query (i,j)=matrixValue s w i j := by
  have initial : RowInv s w s := ⟨pc,MatrixFrame.refl s,by omega,fun a b h _ => by omega⟩
  obtain ⟨k,v,trace,cost,good,done⟩ := fill_rows tour w o limit s s large one initial
  have v6 := good.frame.nat 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have last := matrix_rows_done tour w o limit v good.pc (by omega)
  refine ⟨k+1,{v with pc:=83},trace.trans last,?_,{nat := good.frame.nat, real := good.frame.real, high := good.frame.high},rfl,?_⟩
  · rw [zero,Nat.sub_zero] at cost
    omega
  · intro i j hi hj
    exact good.previous i j (by omega) hj

end OMA.TspRecovery
