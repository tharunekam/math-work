import TenUnivariatePacket
import TenGramRow025
import TenHornerRow025

namespace Erdos132.TenPhysicalRow025
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow025.data
  reduced := TenHornerRow025.data
  model := TenHornerRow025.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow025.checked
  reductions := TenHornerRow025.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow025.decoded

end Erdos132.TenPhysicalRow025
#print axioms Erdos132.TenPhysicalRow025.packet
