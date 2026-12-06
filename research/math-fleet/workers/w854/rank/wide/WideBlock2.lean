import WideRanks

namespace ForwardRanks854.Table
open ForwardRanks854.Bands

def wideRows2 : List (ℕ × ℕ) := [(142823,172422),(416676,209459),(495479,220005),(524286,223849),(790324,259214),(876143,270587),(1048572,293247)]

set_option maxRecDepth 250000 in
theorem auditWide2 (seed : F 1048572 = 152912) : Good 1048572 wideRows2 :=
  wideSeal 1048572 1048572 2048 152912 wideRows2 ok2048 (by decide) seed (by decide +kernel)

end ForwardRanks854.Table

#print axioms ForwardRanks854.Table.auditWide2
