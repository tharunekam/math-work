import FoldStrict

namespace A257926Finite.Legendre
open FoldRank

set_option maxRecDepth 32768
set_option maxHeartbeats 0

example : Packet 219187 0 86 26092 := by
  apply FoldStrict.tested
  decide +kernel

example : Packet 258678281 106 11 374175 := by
  apply FoldStrict.tested
  decide +kernel

example : Packet 127987787 96 98 1373779 := by
  apply FoldStrict.tested
  decide +kernel

example : Packet 138074411 106 126 1626264 := by
  apply FoldStrict.tested
  decide +kernel

end A257926Finite.Legendre
