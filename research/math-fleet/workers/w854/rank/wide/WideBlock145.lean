import WideRanks

namespace ForwardRanks854.Table
open ForwardRanks854.Bands

def wideRows145 : List (ℕ × ℕ) := [(524286,28137686),(1048572,28189951),(1077730,28192873),(1572858,28242150),(2097144,28294194)]

set_option maxRecDepth 250000 in
theorem auditWide145 (seed : F 267385860 = 28085393) : Good 267385860 wideRows145 :=
  wideSeal 267385860 2097144 23552 28085393 wideRows145 ok23552 (by decide) seed (by decide +kernel)

end ForwardRanks854.Table

#print axioms ForwardRanks854.Table.auditWide145
