import TenUnivariatePacket
import TenGramRow020
import TenHornerRow020

namespace Erdos132.TenPhysicalRow020
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow020.data
  reduced := TenHornerRow020.data
  model := TenHornerRow020.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow020.checked
  reductions := TenHornerRow020.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow020.decoded

end Erdos132.TenPhysicalRow020
#print axioms Erdos132.TenPhysicalRow020.packet
