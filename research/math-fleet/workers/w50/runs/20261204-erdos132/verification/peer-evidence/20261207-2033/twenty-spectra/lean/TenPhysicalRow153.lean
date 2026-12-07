import TenUnivariatePacket
import TenGramRow153
import TenHornerRow153

namespace Erdos132.TenPhysicalRow153
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow153.data
  reduced := TenHornerRow153.data
  model := TenHornerRow153.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow153.checked
  reductions := TenHornerRow153.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow153.decoded

end Erdos132.TenPhysicalRow153
#print axioms Erdos132.TenPhysicalRow153.packet
