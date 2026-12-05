module

prelude
public import Init

@[expose] public section
namespace Erdos41.RmsGeometricScalar

def A : Nat := 512
def B : Nat := 511
def J : Nat := 65536
def M : Nat := 3072
def E : Nat := 12300
def D : Nat := 96

def shift (d : Nat) : Nat :=
  if d<2 then 30 else
  if d<4 then 29 else
  if d<6 then 28 else
  if d<8 then 27 else
  if d<10 then 26 else
  if d<12 then 25 else
  if d<15 then 24 else
  if d<17 then 23 else
  if d<20 then 22 else
  if d<22 then 21 else
  if d<25 then 20 else
  if d<28 then 19 else
  if d<31 then 18 else
  if d<34 then 17 else
  if d<37 then 16 else
  if d<41 then 15 else
  if d<44 then 14 else
  if d<48 then 13 else
  if d<53 then 12 else
  if d<57 then 11 else
  if d<62 then 10 else
  if d<68 then 9 else
  if d<74 then 8 else
  if d<81 then 7 else
  if d<89 then 6 else
  if d<99 then 5 else
  if d<112 then 4 else
  if d<130 then 3 else
  if d<160 then 2 else 1

def coefficients (d : Nat) : Nat × Nat :=
  if d<27 then (96,96) else
  if d<74 then (86,105) else
  if d<104 then (78,111) else
  if d<131 then (72,115) else
  if d<178 then (67,118) else
  if d<235 then (55,124) else
  if d<281 then (45,128) else
  if d<355 then (39,130) else
  if d<459 then (27,133) else
  if d<498 then (21,134) else
  (14,135)

def safe (d : Nat) : Bool :=
  let s := shift d
  decide (B^(12*s)*(A^(12*d)+B^(12*d))≤A^(12*(s+d)) ∧
    4*d+6*s≤E ∧ 2*d+6*s≤E ∧ d+s<J ∧ (coefficients d).1^2+(coefficients d).2^2≤2*D^2)

def term (d : Nat) : Nat :=
  let s := shift d
  let x := 4*d+6*s
  let y := 2*d+6*s
  (if d=0 then 1 else 2)*(J-d-s)*((coefficients d).1*(B^x*A^(E-x))+(coefficients d).2*(B^y*A^(E-y)))

def Z : Nat := ((List.range (M+1)).map term).sum
def low := (A^4-B^4)^4*Z^2
def high := D^2*A^(2*E)*(8*J*(A^4-B^4)+16*A^4)*(J*(A^12-B^12)+2*A^12)

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

theorem safe_all : ((List.range (M+1)).all safe)=true := by decide +kernel

theorem safe_of_le (d : Nat) (hd : d≤M) :
    B^(12*shift d)*(A^(12*d)+B^(12*d))≤A^(12*(shift d+d)) ∧
    4*d+6*shift d≤E ∧ 2*d+6*shift d≤E ∧ d+shift d<J ∧ (coefficients d).1^2+(coefficients d).2^2≤2*D^2 := by
  have h := List.all_eq_true.mp safe_all d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

/-- The rank-bin signal clears the full 3/2 cubic price, even after
retaining the conservative exceptional contribution. -/
theorem three_halves : 3*high<2*low := by decide +kernel

end Erdos41.RmsGeometricScalar
#print axioms Erdos41.RmsGeometricScalar.safe_all
#print axioms Erdos41.RmsGeometricScalar.safe_of_le
#print axioms Erdos41.RmsGeometricScalar.three_halves
