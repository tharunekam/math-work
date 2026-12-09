import Paths

namespace OMA.TspRecovery
open OMA.S_mo_515627

def initialRegisters (n : Nat) : Registers :=
  ⟨0,Function.update (fun _ => 0) 0 n,fun _ => 0,fun _ => 0⟩

/-- The loop at PC 20 starts with disjoint active and output arrays and a fixed pivot. -/
structure AtInitialize (tour : Bool) (n : Nat) (s : Registers) : Prop where
  address : s.pc=20
  size : s.natReg 0=n
  zero : s.natReg 1=0
  one : s.natReg 2=1
  pivot : s.natReg 3=n-1
  base : s.natReg 4=n+64
  output : s.natReg 5=n+64+n
  active : s.natReg 6=n-(if tour then 1 else 0)
  index : s.natReg 7=0
  emitted : s.natReg 18=(if tour then 1 else 0)
  firstQuery : s.natReg 19=1
  mode : s.natReg 20=(if tour then 1 else 0)
  count : s.realReg 3=0
  unit : s.realReg 1=1
  multiplier : s.realReg 2=3
  boundSeed : s.realReg 5=1
  pinScale : s.realReg 7=6
  query : s.query=fun _ => 0
  pivotOutput : tour=true → s.natReg (n+64+n)=n-1

theorem header_exec (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) :
    ∃ ticks t, W254.Exec (program tour) w o limit ticks (initialRegisters n) t ∧
      ticks=(if tour then 20 else 18) ∧ AtInitialize tour n t := by
  cases tour with
  | false =>
    let pcs : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
    let t := follow false w o limit pcs (initialRegisters n)
    refine ⟨18,t,?_,rfl,?_⟩
    · exact follow_sound false w o limit pcs _ (by decide) (by
        simp [pcs,aligned,advance,initialRegisters,Function.update])
    · constructor <;> simp [t,pcs,follow,advance,initialRegisters,Function.update]
  | true =>
    let pcs : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
    let t := follow true w o limit pcs (initialRegisters n)
    refine ⟨20,t,?_,rfl,?_⟩
    · exact follow_sound true w o limit pcs _ (by decide) (by
        simp (disch := omega) [pcs,aligned,advance,initialRegisters,Function.update])
    · constructor <;> simp (disch := omega) [t,pcs,follow,advance,initialRegisters,Function.update] <;> omega

#print axioms header_exec
end OMA.TspRecovery
