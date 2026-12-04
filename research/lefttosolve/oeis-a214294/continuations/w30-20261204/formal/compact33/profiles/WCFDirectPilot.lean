import WeightedLayout
import WCF16B2Data

/-! Same actual packet, input and target as WCFSparsePilot, with the general weighted checker. -/
namespace CapDP.Packed.WCF16B2.DirectPilot
open CapDP.SymbolicImage CapDP.WeightedImage CapDP.WeightedPhysical

theorem check : direct child (freeLayout 16)
    ⟨root 2 0,root 3 1,0⟩ 1=true := by decide +kernel

theorem inclusion {ins outs : List PairDigit} {gs : List CapDP.RowMachine.Digit}
    (actual : ImagePath (freeLayout 16) 0 ins gs outs) (one : cost (freeLayout 16) ins gs=1)
    (input : Reads child (root 2 0) ins) : Reads child (root 3 1) outs :=
  direct_path child dead actual check one.symm input

end CapDP.Packed.WCF16B2.DirectPilot
