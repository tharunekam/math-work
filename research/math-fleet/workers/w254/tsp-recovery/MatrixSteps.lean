import Paths

namespace OMA.TspRecovery
open OMA.S_mo_515627

attribute [local simp] aligned follow advance Function.update

private theorem boundedList (pcs : List Nat) (ok : pcs.all (fun i => decide (i < 217))=true) :
    ∀ i∈pcs, i<217 := fun i hi => of_decide_eq_true (List.all_eq_true.mp ok i hi)

theorem outer_final (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=39) (g : s.natReg 6 ≤ s.natReg 2) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=109} := by
  let pcs : List Nat := [39]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=109} := by
    simp_all [pcs]
  exact done ▸ h

theorem outer_more (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=39) (g : ¬ s.natReg 6 ≤ s.natReg 2) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=40} := by
  let pcs : List Nat := [39]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=40} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_start (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=40)  :
    W254.Exec (program tour) w o limit 4 s
      {s with pc:=44, natReg:=Function.update s.natReg 7 0, realReg :=Function.update s.realReg 6 ((s.realReg 7*s.realReg 3+s.realReg 1)*s.realReg 4)} := by
  let pcs : List Nat := [40,41,42,43]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=44, natReg:=Function.update s.natReg 7 0, realReg :=Function.update s.realReg 6 ((s.realReg 7*s.realReg 3+s.realReg 1)*s.realReg 4)} := by
    simp_all [pcs]
    funext r
    by_cases eq : r=6 <;> simp [Function.update,eq]
  exact done ▸ h

theorem matrix_rows_done (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=44) (g : s.natReg 6 ≤ s.natReg 7) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=83} := by
  let pcs : List Nat := [44]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=83} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_row_begin (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=44) (g : ¬ s.natReg 6 ≤ s.natReg 7) (base : 32 ≤ s.natReg 4) :
    W254.Exec (program tour) w o limit 4 s
      {s with pc:=48, natReg :=Function.update (Function.update (Function.update s.natReg 9 (s.natReg 4+s.natReg 7)) 10 (s.natReg (s.natReg 4+s.natReg 7))) 8 0} := by
  have addr : s.natReg 4+s.natReg 7 ≠ 9 := by omega
  let pcs : List Nat := [44,45,46,47]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=48, natReg :=Function.update (Function.update (Function.update s.natReg 9 (s.natReg 4+s.natReg 7)) 10 (s.natReg (s.natReg 4+s.natReg 7))) 8 0} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_cols_done (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=48) (g : s.natReg 6 ≤ s.natReg 8) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=81} := by
  let pcs : List Nat := [48]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=81} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_col_begin (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=48) (g : ¬ s.natReg 6 ≤ s.natReg 8) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=49} := by
  let pcs : List Nat := [48]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=49} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_row_next (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=81)  :
    W254.Exec (program tour) w o limit 2 s
      {s with pc:=44, natReg:=Function.update s.natReg 7 (s.natReg 7+s.natReg 2)} := by
  let pcs : List Nat := [81,82]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=44, natReg:=Function.update s.natReg 7 (s.natReg 7+s.natReg 2)} := by
    simp_all [pcs]
  exact done ▸ h

end OMA.TspRecovery
