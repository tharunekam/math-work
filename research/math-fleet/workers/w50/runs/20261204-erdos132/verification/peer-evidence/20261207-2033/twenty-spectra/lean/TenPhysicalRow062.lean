import TenUnivariatePacket
import TenGramRow062
import TenHornerRow062

namespace Erdos132.TenPhysicalRow062
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow062.data
  reduced := TenHornerRow062.data
  model := TenHornerRow062.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow062.checked
  reductions := TenHornerRow062.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow062.decoded

end Erdos132.TenPhysicalRow062
#print axioms Erdos132.TenPhysicalRow062.packet
