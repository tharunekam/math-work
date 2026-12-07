module
prelude
public import Init.Data.List.Basic
public import Init.Data.Nat.Lemmas
public import Init.TacticsExtra

@[expose] public section
namespace Erdos41.NineEighthsScalar

def shift (d : Nat) : Nat := if d<2 then 4 else if d<5 then 3 else if d<9 then 2 else 1

def term (J d : Nat) : Nat :=
  let s := shift d
  let x := 4*d+6*s
  let y := 2*d+6*s
  (if d=0 then 1 else 2)*(J-d-s)*(64^x*65^(664-x)+64^y*65^(664-y))

def Z (J : Nat) := ((List.range 161).map (term J)).sum
def high (J : Nat) := 65^(2*664)*(8*J*(65^4-64^4)+16*65^4)*(J*(65^12-64^12)+2*65^12)
def low (J : Nat) := (65^4-64^4)^4*(Z J)^2

set_option exponentiation.threshold 65536
set_option maxRecDepth 32768
set_option maxHeartbeats 14000000

theorem nine : 9*high 68086<8*low 68086 := by decide +kernel
theorem predecessor : 8*low 68085≤9*high 68085 := by decide +kernel

end Erdos41.NineEighthsScalar
#print axioms Erdos41.NineEighthsScalar.nine
#print axioms Erdos41.NineEighthsScalar.predecessor
