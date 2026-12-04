import WCF16B2SharedData

namespace CapDP.Packed.WCF16B2.Shared.C09
open CapDP.WeightedPhysical CapDP.SymbolicImage CapDP.WeightedImage

theorem check : CapDP.SharedMoves.check child (freeLayout 16) (column 9)=true := by decide +kernel

theorem inclusion (used extra : Nat) (bound : used+extra≤2)
    {ins outs : List PairDigit} {digits : List CapDP.RowMachine.Digit}
    (physical : ImagePath (freeLayout 16) 0 ins digits outs) (rem : extra=cost (freeLayout 16) ins digits)
    (input : Reads child (root 9 used) ins) : Reads child (root 10 (used+extra)) outs :=
  CapDP.SharedMoves.path child dead physical (t:=task 9 used extra) rfl check (in_column 9 used extra bound) rem input

end CapDP.Packed.WCF16B2.Shared.C09
