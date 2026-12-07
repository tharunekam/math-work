import TenUnivariatePacket
import TenGramRow123
import TenHornerRow123

namespace Erdos132.TenPhysicalRow123
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow123.data
  reduced := TenHornerRow123.data
  model := TenHornerRow123.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow123.checked
  reductions := TenHornerRow123.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow123.decoded

end Erdos132.TenPhysicalRow123
#print axioms Erdos132.TenPhysicalRow123.packet
