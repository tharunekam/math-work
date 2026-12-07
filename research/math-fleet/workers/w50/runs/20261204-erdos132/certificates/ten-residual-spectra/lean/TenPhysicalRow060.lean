import TenUnivariatePacket
import TenGramRow060
import TenHornerRow060

namespace Erdos132.TenPhysicalRow060
open Erdos132.TenUnivariate (Packet)

def packet : Packet where
  base := TenGramRow060.data
  reduced := TenHornerRow060.data
  model := TenHornerRow060.model
  palette_pos := by decide
  palette_le := by decide
  generator_lt := by decide
  labels := rfl
  gram := TenGramRow060.checked
  reductions := TenHornerRow060.checked
  no_minors := rfl
  no_factors := by decide
  identification := TenHornerRow060.decoded

end Erdos132.TenPhysicalRow060
#print axioms Erdos132.TenPhysicalRow060.packet
