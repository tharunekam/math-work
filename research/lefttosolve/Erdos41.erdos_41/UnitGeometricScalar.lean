module
prelude
public import Init

@[expose] public section
namespace Erdos41.UnitGeometricScalar

def A : Nat := 65
def B : Nat := 64
def bins : Nat := 2048
def maxOffset : Nat := 160
def power : Nat := 664

/-- Upper rank-bin shift for the sum of the two physical cubic endpoints. -/
def shift (d : Nat) : Nat :=
  if d<2 then 4 else if d<5 then 3 else if d<9 then 2 else 1

def safe (d : Nat) : Bool :=
  let s := shift d
  decide (B^(12*s)*(A^(12*d)+B^(12*d))≤A^(12*(s+d)) ∧
    4*d+6*s≤power ∧ 2*d+6*s≤power ∧ d+s<bins)

def term (d : Nat) : Nat :=
  let s := shift d
  let x := 4*d+6*s
  let y := 2*d+6*s
  (if d=0 then 1 else 2)*(bins-d-s)*
    (B^x*A^(power-x) + B^y*A^(power-y))

def numerator : Nat := ((List.range (maxOffset+1)).map term).sum

def lower : Nat := (A^4-B^4)^4 * numerator^2

def upper : Nat := A^(2*power) * (8*bins*(A^4-B^4)+16*A^4) *
  (bins*(A^12-B^12)+2*A^12)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem safe_all : ((List.range (maxOffset+1)).all safe)=true := by decide +kernel

theorem safe_of_le (d : Nat) (hd : d≤maxOffset) :
    B^(12*shift d)*(A^(12*d)+B^(12*d))≤A^(12*(shift d+d)) ∧
    4*d+6*shift d≤power ∧ 2*d+6*shift d≤power ∧ d+shift d<bins := by
  have h := List.all_eq_true.mp safe_all d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

theorem smoothing : A^3≤B^4 := by decide +kernel

/-- Exact final contradiction for the geometric rank-bin parameters. -/
theorem separated : upper<lower := by decide +kernel

/-- The same integer comparison has room for a 107/100 cubic cap. -/
theorem shell_separated : 107*upper<100*lower := by decide +kernel

/-- After a 107/100 violation, monotonicity preserves the 106/100
violation on the indicated rank interval. -/
theorem persistence_scale : 106*1001^3≤107*1000^3 := by decide +kernel

end Erdos41.UnitGeometricScalar
#print axioms Erdos41.UnitGeometricScalar.safe_all
#print axioms Erdos41.UnitGeometricScalar.safe_of_le
#print axioms Erdos41.UnitGeometricScalar.smoothing
#print axioms Erdos41.UnitGeometricScalar.separated
#print axioms Erdos41.UnitGeometricScalar.shell_separated
#print axioms Erdos41.UnitGeometricScalar.persistence_scale
