import TenUnivariatePacket
import TenGramRow037
import TenHornerRow037

namespace Erdos132.TenPhysicalRow037
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow037.data
  reduced := TenHornerRow037.data
  model := TenHornerRow037.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow037.checked
  reductions := TenHornerRow037.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow037.decoded

end Erdos132.TenPhysicalRow037
#print axioms Erdos132.TenPhysicalRow037.packet
