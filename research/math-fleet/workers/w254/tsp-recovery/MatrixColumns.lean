import MatrixSteps
import MatrixCell
import Loops

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- The loop reads the active labels and all controls from a stable register frame. -/
structure MatrixFrame (start s : Registers) : Prop where
  nat : ∀ r, r≠7 → r≠8 → r≠9 → r≠10 → r≠11 → s.natReg r=start.natReg r
  real : ∀ r, r<8 → s.realReg r=start.realReg r

theorem MatrixFrame.refl (s : Registers) : MatrixFrame s s :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem MatrixFrame.trans {s t u : Registers} (a : MatrixFrame s t) (b : MatrixFrame t u) :
    MatrixFrame s u :=
  ⟨fun i h1 h2 h3 h4 h5 => (b.nat i h1 h2 h3 h4 h5).trans (a.nat i h1 h2 h3 h4 h5),
   fun i h => (b.real i h).trans (a.real i h)⟩

theorem MatrixFrame.high {s t : Registers} (f : MatrixFrame s t) (r : Nat) (hr : 32≤r) :
    t.natReg r=s.natReg r := f.nat r (by omega) (by omega) (by omega) (by omega) (by omega)

def matrixValue (s : Registers) (w : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  let x := s.natReg (s.natReg 4+i)
  let y := s.natReg (s.natReg 4+j)
  let e := machineEffective s w
  if s.natReg 19 ≤ s.natReg 1 then
    let v := e x y - e (s.natReg 16) x - e (s.natReg 16) y
    (v+(if x=s.natReg 15 then s.realReg 6 else 0))+(if y=s.natReg 15 then s.realReg 6 else 0)
  else e x y

theorem cell_value_eq {start s : Registers} (w : Nat → Nat → ℝ) (frame : MatrixFrame start s)
    (large : 32≤ start.natReg 4) (i j : Nat)
    (row : s.natReg 10=start.natReg (start.natReg 4+i)) (col : s.natReg 8=j) :
    machineCell s w=matrixValue start w i j := by
  have base := frame.nat 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have mem := frame.high (start.natReg 4+j) (by omega)
  have ctrl (r : Nat) (hi : r<7 ∨ 11<r) : s.natReg r=start.natReg r :=
    frame.nat r (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [machineCell,matrixValue,machineEffective,row,col,base,mem,
    ctrl 1 (by decide),ctrl 3 (by decide),ctrl 15 (by decide),ctrl 16 (by decide),
    ctrl 19 (by decide),ctrl 20 (by decide),frame.real 6 (by decide)]

def GridBefore (i j a b : Nat) : Prop := a < i ∨ a=i ∧ b<j

structure ColInv (start : Registers) (w : Nat → Nat → ℝ) (row : Nat) (s : Registers) : Prop where
  pc : s.pc=48
  frame : MatrixFrame start s
  rowIndex : s.natReg 7=row
  value : s.natReg 10=start.natReg (start.natReg 4+row)
  column_bound : s.natReg 8≤ start.natReg 6
  previous : ∀ a b, a<start.natReg 6 → b<start.natReg 6 → GridBefore row (s.natReg 8) a b →
    s.query (a,b)=matrixValue start w a b

theorem fill_columns (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (start s : Registers) (row : Nat) (large : 32≤ start.natReg 4) (unit : start.natReg 2=1)
    (initial : ColInv start w row s) :
    ∃ ticks t, W254.Exec (program tour) w o limit ticks s t ∧
      ticks≤(start.natReg 6-s.natReg 8)*33 ∧ ColInv start w row t ∧ t.natReg 8=start.natReg 6 := by
  apply W254.Steps.bounded_loop (ColInv start w row) (fun t => t.natReg 8=start.natReg 6)
    (fun t => start.natReg 6-t.natReg 8) 33 _ s initial
  intro z inv notDone
  have k := inv.frame.nat 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have one := inv.frame.nat 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have base := inv.frame.nat 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have upper := inv.column_bound
  have first := matrix_col_begin tour w o limit z inv.pc (by omega)
  let u := {z with pc:=49}
  have toU : MatrixFrame start u := ⟨inv.frame.nat,inv.frame.real⟩
  have correct := cell_value_eq w (s:=u) (start:=start) toU large row (z.natReg 8) inv.value rfl
  obtain ⟨p,hp,t,trace,atpc,inc,write,preserve,rr⟩ :=
    matrix_cell tour w o limit u rfl (show 32≤z.natReg 4 by omega)
  change t.natReg 8=z.natReg 8+z.natReg 2 at inc
  change t.query=Function.update z.query (z.natReg 7,z.natReg 8) (machineCell u w) at write
  rw [inv.rowIndex,correct] at write
  have keep : MatrixFrame z t :=
    ⟨fun r _ r8 r9 _ r11 => preserve r r8 r9 r11,rr⟩
  refine ⟨1+p,t,first.trans trace,by omega,⟨atpc,inv.frame.trans keep,?_,?_,by omega,?_⟩,by omega⟩
  · exact (preserve 7 (by decide) (by decide) (by decide)).trans inv.rowIndex
  · exact (preserve 10 (by decide) (by decide) (by decide)).trans inv.value
  · intro a b ha hb done
    rw [write]
    by_cases hit : (a,b)=(row,z.natReg 8)
    · have ea := congrArg Prod.fst hit
      have eb := congrArg Prod.snd hit
      change a=row at ea
      change b=z.natReg 8 at eb
      subst a
      subst b
      exact Function.update_self ..
    · rw [Function.update_of_ne hit]
      apply inv.previous a b ha hb
      unfold GridBefore at done ⊢
      by_cases ea : a=row
      · have eb : b≠z.natReg 8 := fun eq => hit (by rw [ea,eq])
        omega
      · omega

end OMA.TspRecovery
