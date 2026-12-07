import TenUnivariatePacket
import TenGramRow066
import TenHornerRow066

namespace Erdos132.TenPhysicalRow066
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow066.data
  reduced := TenHornerRow066.data
  model := TenHornerRow066.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow066.checked
  reductions := TenHornerRow066.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow066.decoded

end Erdos132.TenPhysicalRow066
#print axioms Erdos132.TenPhysicalRow066.packet
