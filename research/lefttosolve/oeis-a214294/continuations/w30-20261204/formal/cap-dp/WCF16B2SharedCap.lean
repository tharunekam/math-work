import UpperEnvelope
import WCF16B2Seam
import WCF16B2SharedAll

namespace CapDP.Packed.WCF16B2.Shared
open OMA.S_oeis_a214294 Packing33Pilot CapDP.UpperChart

def envelope : Envelope where
  child := child
  dead := dead
  root := root
  initial := by rfl
  layer := by
    intro j used extra hj hb ins outs gs phys rem input
    exact CapDP.SharedMoves.path child dead phys (t:=task j used extra) rfl check (in_all j used extra hj hb) rem.symm input
  low := by
    intro rev b hb
    cases rev <;> interval_cases b <;> rfl
  seam := Seam.check

theorem upper_cap_bound {F : Family} (valid : IsPacking 33 F) :
    5≤((holes 33 F).filter (fun p => p.1<16)).card := top_at_least_five envelope valid

end CapDP.Packed.WCF16B2.Shared
