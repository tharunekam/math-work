import RoundStep
import EmitLast

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem round_final (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) (first : Bool) (a b : Nat) (U out : List Nat) (s : Registers)
    (state : AtRound tour n w first a b U out s) (hk : U.length=1) :
    ∃ k≤104+6*n, ∃ t, W254.Exec (program tour) (inputWeight n w) o limit k s t ∧
      t.pc=217 ∧ (List.range n).map t.natReg=out++U := by
  obtain ⟨pc,reg⟩ := state
  have go := outer_final tour (inputWeight n w) o limit s pc (by rw [reg.n6,hk,reg.n2])
  let u : Registers := {s with pc:=109}
  obtain ⟨j,hj,t,last,halt,reads⟩ := final_output tour (inputWeight n w) o limit u rfl reg.n1 reg.n2
    (by change 32 ≤ s.natReg 5; rw [reg.n5]; omega)
    (by change s.natReg 0 ≤ s.natReg 5; rw [reg.n0,reg.n5]; omega)
  change j≤6*s.natReg 0+103 at hj
  rw [reg.n0] at hj
  refine ⟨1+j,by omega,t,go.trans last,halt,?_⟩
  have total := reg.total
  cases U with
  | nil => simp at hk
  | cons x xs =>
    cases xs with
    | cons y ys => simp at hk
    | nil =>
      apply List.ext_getElem (by simp only [List.length_map,List.length_range,List.length_append,List.length_singleton] at total ⊢; omega)
      intro i hi ht
      simp only [List.getElem_map,List.getElem_range]
      have hil : i<n := by simpa using hi
      have h := reads i (by change i < s.natReg 0; rwa [reg.n0])
      change t.natReg i=(if i=s.natReg 18 then s.natReg (s.natReg 4) else s.natReg (s.natReg 5+i)) at h
      rw [reg.n18,reg.n4,reg.n5] at h
      by_cases eq : i=out.length
      · subst i
        rw [h,if_pos rfl]
        have head := reg.active 0 (by simp)
        simpa [labelAt,List.getElem_append_right] using head
      · have before : i<out.length := by simp only [List.length_singleton] at total; omega
        rw [h,if_neg eq,List.getElem_append_left before]
        simpa [labelAt,List.getElem?_eq_getElem before] using reg.output i before

end OMA.TspRecovery
