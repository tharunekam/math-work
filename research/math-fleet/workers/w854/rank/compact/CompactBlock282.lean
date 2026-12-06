import CompactBands

namespace ForwardRanks854.Table
open ForwardRanks854.Bands

def auditRows282 : List (ℕ × ℕ) := [(524286,16082927)]

set_option maxRecDepth 250000 in
theorem auditBlock282 (seed : F 147848652 = 16029116) : Good 147848652 auditRows282 :=
  certifyBlock 147848652 524286 17408 16029116 auditRows282 ok17408 (by decide) seed (by decide +kernel)

end ForwardRanks854.Table

#print axioms ForwardRanks854.Table.auditBlock282
