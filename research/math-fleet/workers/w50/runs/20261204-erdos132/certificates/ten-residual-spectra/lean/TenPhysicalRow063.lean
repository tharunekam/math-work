import TenUnivariatePacket
import TenGramRow063
import TenHornerRow063

namespace Erdos132.TenPhysicalRow063
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow063.data
  reduced := TenHornerRow063.data
  model := TenHornerRow063.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow063.checked
  reductions := TenHornerRow063.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow063.decoded

end Erdos132.TenPhysicalRow063
#print axioms Erdos132.TenPhysicalRow063.packet
