import TenUnivariatePacket
import TenGramRow019
import TenHornerRow019

namespace Erdos132.TenPhysicalRow019
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow019.data
  reduced := TenHornerRow019.data
  model := TenHornerRow019.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow019.checked
  reductions := TenHornerRow019.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow019.decoded

end Erdos132.TenPhysicalRow019
#print axioms Erdos132.TenPhysicalRow019.packet
