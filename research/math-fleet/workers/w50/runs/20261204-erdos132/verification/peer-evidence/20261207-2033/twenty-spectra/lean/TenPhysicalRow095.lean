import TenUnivariatePacket
import TenGramRow095
import TenHornerRow095

namespace Erdos132.TenPhysicalRow095
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow095.data
  reduced := TenHornerRow095.data
  model := TenHornerRow095.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow095.checked
  reductions := TenHornerRow095.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow095.decoded

end Erdos132.TenPhysicalRow095
#print axioms Erdos132.TenPhysicalRow095.packet
