import TenUnivariatePacket
import TenGramRow008
import TenHornerRow008

namespace Erdos132.TenPhysicalRow008
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow008.data
  reduced := TenHornerRow008.data
  model := TenHornerRow008.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow008.checked
  reductions := TenHornerRow008.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow008.decoded

end Erdos132.TenPhysicalRow008
#print axioms Erdos132.TenPhysicalRow008.packet
