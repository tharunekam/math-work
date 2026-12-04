import RankPacking

/-! Targeted kernel checks for escape fields absent from the two small trees. -/
set_option autoImplicit false
namespace SevenHigh.RankPilot.Edges
open SevenHigh.RankPacking

def observe (buf : Nat) : Bool × Nat × Nat :=
  let r := readCode buf
  match r.1 with
  | .rank k => (true,k,r.2)
  | .explicitDelta d => (false,d,r.2)

theorem gamma5 : observe 224 = (true,5,1) := by decide +kernel
#print axioms gamma5

theorem gamma14 : observe 10784 = (true,14,1) := by decide +kernel
#print axioms gamma14

theorem explicit0 : observe 128 = (false,0,1) := by decide +kernel
#print axioms explicit0

theorem explicitShift : observe 2419136 = (false,108032,1) := by decide +kernel
#print axioms explicitShift

end SevenHigh.RankPilot.Edges
