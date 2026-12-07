import TenUnivariatePacket
import TenGramRow004
import TenHornerRow004

namespace Erdos132.TenPhysicalRow004
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow004.data
  reduced := TenHornerRow004.data
  model := TenHornerRow004.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow004.checked
  reductions := TenHornerRow004.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow004.decoded

end Erdos132.TenPhysicalRow004
#print axioms Erdos132.TenPhysicalRow004.packet
