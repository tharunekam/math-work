import TenUnivariatePacket
import TenGramRow226
import TenHornerRow226

namespace Erdos132.TenPhysicalRow226
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow226.data
  reduced := TenHornerRow226.data
  model := TenHornerRow226.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow226.checked
  reductions := TenHornerRow226.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow226.decoded

end Erdos132.TenPhysicalRow226
#print axioms Erdos132.TenPhysicalRow226.packet
