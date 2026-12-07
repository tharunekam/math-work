import TenUnivariatePacket
import TenGramRow219
import TenHornerRow219

namespace Erdos132.TenPhysicalRow219
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow219.data
  reduced := TenHornerRow219.data
  model := TenHornerRow219.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow219.checked
  reductions := TenHornerRow219.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow219.decoded

end Erdos132.TenPhysicalRow219
#print axioms Erdos132.TenPhysicalRow219.packet
