import CompactBands

namespace ForwardRanks854.Table
open ForwardRanks854.Bands

def auditRows0 : List (ℕ × ℕ) := [(143083,22232),(342531,52739),(524286,79325)]

set_option maxRecDepth 250000 in
theorem auditBlock0 : Good 0 auditRows0 :=
  certifyBlock 0 524286 24301 0 auditRows0 ok24301 (by decide) initial (by decide +kernel)

end ForwardRanks854.Table

#print axioms ForwardRanks854.Table.auditBlock0
