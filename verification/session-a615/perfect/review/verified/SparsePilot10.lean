import SparsePacked
import SparseSeed

namespace Cage70.Strip.Search
open Cage70.Geometry.RootDistance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def proof10 : Script := unpack 44 0x1a3e80e6e7cf373d61af6afde4d15ab8800fcd6d37800a76765bc006831b0da003e57d76d00244b6b328014b57551c00ba31b036006757d7090038cb6b03801ef575484010c29a83e009053d305004d4969008029347444c015e21a02200b954d45d0061c9e9ad803374b494c01b023a2a2

theorem replay10 : rejects proof10 (seed true false) = true := by
  decide +kernel
#print axioms replay10

theorem reject10 {R : Inc} (h : Ok R (seed true false)) : False :=
  rejects_sound (p := proof10) (g := (seed true false).g)
    (a := (seed true false).req) replay10 h
#print axioms reject10

end Cage70.Strip.Search
