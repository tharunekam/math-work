import CompactBands

namespace ForwardRanks854.Table
open ForwardRanks854.Bands

def auditRows1 : List (ℕ × ℕ) := [(62301,88292),(279880,119034),(346725,128340),(524286,152912)]

set_option maxRecDepth 250000 in
theorem auditBlock1 (seed : F 524286 = 79325) : Good 524286 auditRows1 :=
  certifyBlock 524286 524286 1536 79325 auditRows1 ok1536 (by decide) seed (by decide +kernel)

end ForwardRanks854.Table

#print axioms ForwardRanks854.Table.auditBlock1
