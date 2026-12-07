import TenUnivariatePacket
import TenGramRow174
import TenHornerRow174

namespace Erdos132.TenPhysicalRow174
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow174.data
  reduced := TenHornerRow174.data
  model := TenHornerRow174.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow174.checked
  reductions := TenHornerRow174.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow174.decoded

end Erdos132.TenPhysicalRow174
#print axioms Erdos132.TenPhysicalRow174.packet
