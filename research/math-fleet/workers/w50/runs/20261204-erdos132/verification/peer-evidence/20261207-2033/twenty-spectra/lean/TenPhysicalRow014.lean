import TenUnivariatePacket
import TenGramRow014
import TenHornerRow014

namespace Erdos132.TenPhysicalRow014
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow014.data
  reduced := TenHornerRow014.data
  model := TenHornerRow014.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow014.checked
  reductions := TenHornerRow014.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow014.decoded

end Erdos132.TenPhysicalRow014
#print axioms Erdos132.TenPhysicalRow014.packet
