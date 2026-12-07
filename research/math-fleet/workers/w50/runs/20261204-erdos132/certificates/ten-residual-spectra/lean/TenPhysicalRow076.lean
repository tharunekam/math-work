import TenUnivariatePacket
import TenGramRow076
import TenHornerRow076

namespace Erdos132.TenPhysicalRow076
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow076.data
  reduced := TenHornerRow076.data
  model := TenHornerRow076.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow076.checked
  reductions := TenHornerRow076.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow076.decoded

end Erdos132.TenPhysicalRow076
#print axioms Erdos132.TenPhysicalRow076.packet
