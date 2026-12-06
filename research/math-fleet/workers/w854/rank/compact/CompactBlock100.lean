import CompactBands

namespace ForwardRanks854.Table
open ForwardRanks854.Bands

def auditRows100 : List (ℕ × ℕ) := [(524286,6079010)]

set_option maxRecDepth 250000 in
theorem auditBlock100 (seed : F 52428600 = 6022289) : Good 52428600 auditRows100 :=
  certifyBlock 52428600 524286 10752 6022289 auditRows100 ok10752 (by decide) seed (by decide +kernel)

end ForwardRanks854.Table

#print axioms ForwardRanks854.Table.auditBlock100
