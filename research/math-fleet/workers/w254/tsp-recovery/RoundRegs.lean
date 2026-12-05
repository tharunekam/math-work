import RoundChoice
import MatrixRows
import Magnitude

namespace OMA.TspRecovery
open OMA.S_mo_515627

def logicalWeight (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) : Nat → Nat → ℝ :=
  if tour then shifted (effectiveWeight n w) (fun x => -effectiveWeight n w (n-1) x)
  else effectiveWeight n w

def commonMagnitude (n : Nat) (w : Nat → Nat → ℝ) : ℝ := 3 * inputMagnitude n w

theorem logical_symmetric (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) :
    logicalWeight tour n w i j=logicalWeight tour n w j i := by
  cases tour with
  | false => exact effectiveWeight_symm n w _ _
  | true => exact shiftedWeight_symm n w _ _ _

theorem logical_bounded (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) :
    |logicalWeight tour n w i j|≤commonMagnitude n w := by
  cases tour with
  | true => exact shiftedWeight_abs_le n w _ _ _
  | false =>
    have h := effectiveWeight_abs_le n w i j
    have D := inputMagnitude_nonneg n w
    change |effectiveWeight n w i j|≤3*inputMagnitude n w
    linarith

/-- Logical meaning of the control registers and the two disjoint buffers.
Scratch registers and pre-existing query entries are unconstrained. -/
structure RoundRegs (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (first : Bool)
    (a b : Nat) (U out : List Nat) (s : Registers) : Prop where
  n0 : s.natReg 0=n
  n1 : s.natReg 1=0
  n2 : s.natReg 2=1
  n3 : s.natReg 3=n-1
  n4 : s.natReg 4=n+64
  n5 : s.natReg 5=n+64+n
  n6 : s.natReg 6=U.length
  n15 : s.natReg 15=b
  n16 : s.natReg 16=a
  n18 : s.natReg 18=out.length
  n19 : s.natReg 19=(if first then 1 else 0)
  n20 : s.natReg 20=(if tour then 1 else 0)
  r1 : s.realReg 1=1
  r3 : s.realReg 3=(U.length : ℝ)
  r4 : s.realReg 4=commonMagnitude n w+1
  r7 : s.realReg 7=6
  active : ∀ i, i<U.length → s.natReg (n+64+i)=labelAt U i
  output : ∀ i, i<out.length → s.natReg (n+64+n+i)=labelAt out i
  total : out.length+U.length=n

def RoundState (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (first : Bool)
    (a b : Nat) (U out : List Nat) (s : Registers) : Prop :=
  s.pc=39 ∧ RoundRegs tour n w first a b U out s

theorem RoundRegs.transfer {tour n w first a b U out s t}
    (reg : RoundRegs tour n w first a b U out s)
    (nat : ∀ i : Nat, (i<7 ∨ i=15 ∨ i=16 ∨ i=18 ∨ i=19 ∨ i=20 ∨ 32≤i) →
       t.natReg i=s.natReg i)
    (real : ∀ i : Nat, (i=1 ∨ i=3 ∨ i=4 ∨ i=7) → t.realReg i=s.realReg i) :
    RoundRegs tour n w first a b U out t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,reg.total⟩
  · exact (nat 0 (by decide)).trans reg.n0
  · exact (nat 1 (by decide)).trans reg.n1
  · exact (nat 2 (by decide)).trans reg.n2
  · exact (nat 3 (by decide)).trans reg.n3
  · exact (nat 4 (by decide)).trans reg.n4
  · exact (nat 5 (by decide)).trans reg.n5
  · exact (nat 6 (by decide)).trans reg.n6
  · exact (nat 15 (by decide)).trans reg.n15
  · exact (nat 16 (by decide)).trans reg.n16
  · exact (nat 18 (by decide)).trans reg.n18
  · exact (nat 19 (by decide)).trans reg.n19
  · exact (nat 20 (by decide)).trans reg.n20
  · exact (real 1 (by decide)).trans reg.r1
  · exact (real 3 (by decide)).trans reg.r3
  · exact (real 4 (by decide)).trans reg.r4
  · exact (real 7 (by decide)).trans reg.r7
  · intro i hi
    exact (nat _ (by omega)).trans (reg.active i hi)
  · intro i hi
    exact (nat _ (by omega)).trans (reg.output i hi)

theorem RoundRegs.matrixTransfer {tour n w first a b U out s t}
    (reg : RoundRegs tour n w first a b U out s) (frame : MatrixFrame s t) :
    RoundRegs tour n w first a b U out t :=
  reg.transfer (fun i hi => frame.nat i (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun i hi => frame.real i (by omega))

theorem RoundRegs.effective {tour n w first a b U out s}
    (reg : RoundRegs tour n w first a b U out s) (x y : Nat) :
    machineEffective s (inputWeight n w) x y=logicalWeight tour n w x y := by
  cases tour <;> simp [machineEffective,logicalWeight,reg.n20,reg.n1,reg.n3,
    effectiveWeight,shifted,sub_eq_add_neg]

def roundWeight (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (first : Bool)
    (a b m : Nat) : Nat → Nat → ℝ :=
  let h := logicalWeight tour n w
  if first then h else shifted h (pin h a b ((6*(m:ℝ)+1)*(commonMagnitude n w+1)))

theorem RoundRegs.matrixValue {tour n w first a b U out s}
    (reg : RoundRegs tour n w first a b U out s)
    (penalty : s.realReg 6=(6*(U.length:ℝ)+1)*(commonMagnitude n w+1))
    (i j : Nat) (hi : i<U.length) (hj : j<U.length) :
    OMA.TspRecovery.matrixValue s (inputWeight n w) i j =
      roundWeight tour n w first a b U.length (labelAt U i) (labelAt U j) := by
  simp only [OMA.TspRecovery.matrixValue,reg.n4,reg.active i hi,reg.active j hj,reg.n1,reg.n15,
    reg.n16,reg.n19,penalty,reg.effective,roundWeight]
  cases first <;> simp [shifted,pin] <;> split_ifs <;> ring

end OMA.TspRecovery
