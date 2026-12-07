import TenUnivariatePacket
import TenGramRow139
import TenHornerRow139

namespace Erdos132.TenPhysicalRow139
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow139.data
  reduced := TenHornerRow139.data
  model := TenHornerRow139.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow139.checked
  reductions := TenHornerRow139.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow139.decoded

end Erdos132.TenPhysicalRow139
#print axioms Erdos132.TenPhysicalRow139.packet
