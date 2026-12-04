import SparseMoves
import WeightedLayout
import WCF16B2Data

/-! A genuine 1,285-call cost-one inclusion in the full-height physical packet. -/
namespace CapDP.Packed.WCF16B2.SparsePilot
open CapDP.SymbolicImage CapDP.WeightedImage CapDP.WeightedPhysical

theorem check : CapDP.SparseMoves.check child (freeLayout 16) (root 2 0) (root 3 1) 0 1=true := by
  decide +kernel

theorem inclusion {ins outs : List PairDigit} {gs : List CapDP.RowMachine.Digit}
    (actual : ImagePath (freeLayout 16) 0 ins gs outs) (one : cost (freeLayout 16) ins gs=1)
    (input : Reads child (root 2 0) ins) : Reads child (root 3 1) outs :=
  CapDP.SparseMoves.path child dead actual (k:=0) rfl check one.symm input

end CapDP.Packed.WCF16B2.SparsePilot
