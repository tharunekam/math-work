import WCF16B2SharedData

namespace CapDP.Packed.WCF16B2.Shared
open CapDP.WeightedPhysical

theorem check : CapDP.SharedMoves.check child (freeLayout 16) allColumns=true := by decide +kernel

end CapDP.Packed.WCF16B2.Shared
