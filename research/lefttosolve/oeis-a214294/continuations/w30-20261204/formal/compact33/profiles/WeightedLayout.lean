import WeightedImage

/-! The executable sequence of measured rows and two uncharged open overhang rows. -/
namespace CapDP.WeightedPhysical
open CapDP.SymbolicImage

def freeLayoutFrom (h : Nat) : Nat → Nat → List RowSpec
  | 0, _ => []
  | n+1, r => ⟨decide (h≤r),none⟩ :: freeLayoutFrom h n (r+1)

def freeLayout (h : Nat) := freeLayoutFrom h (h+2) 0

end CapDP.WeightedPhysical
