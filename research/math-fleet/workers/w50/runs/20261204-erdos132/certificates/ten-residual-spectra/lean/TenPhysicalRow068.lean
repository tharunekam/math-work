import TenUnivariatePacket
import TenGramRow068
import TenHornerRow068

namespace Erdos132.TenPhysicalRow068
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow068.data
  reduced := TenHornerRow068.data
  model := TenHornerRow068.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow068.checked
  reductions := TenHornerRow068.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow068.decoded

end Erdos132.TenPhysicalRow068
#print axioms Erdos132.TenPhysicalRow068.packet
