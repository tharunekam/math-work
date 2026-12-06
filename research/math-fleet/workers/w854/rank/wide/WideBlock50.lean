import WideRanks

namespace ForwardRanks854.Table
open ForwardRanks854.Bands

def wideRows50 : List (ℕ × ℕ) := [(229260,9628379),(524286,9659461),(1048572,9714833),(1572858,9769949),(2097144,9825296)]

set_option maxRecDepth 250000 in
theorem auditWide50 (seed : F 85982904 = 9604212) : Good 85982904 wideRows50 :=
  wideSeal 85982904 2097144 13312 9604212 wideRows50 ok13312 (by decide) seed (by decide +kernel)

end ForwardRanks854.Table

#print axioms ForwardRanks854.Table.auditWide50
