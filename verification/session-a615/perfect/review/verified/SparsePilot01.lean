import SparsePacked
import SparseSeed

namespace Cage70.Strip.Search
open Cage70.Geometry.RootDistance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def proof01 : Script := unpack 44 0x1a3e80e64eaf327461d48afb89915126800fcd6d38800a76765c4006831b0d6003e57d76b00244b6b328014b57552400ba31b03a006757d7090038cb6b03801ef575484010c29a83e009053d305004d4969008029347444c015e21a02200b954d45d0061c9e9ad803374b494c01b023a2a2

theorem replay01 : rejects proof01 (seed false true) = true := by
  decide +kernel
#print axioms replay01

theorem reject01 {R : Inc} (h : Ok R (seed false true)) : False :=
  rejects_sound (p := proof01) (g := (seed false true).g)
    (a := (seed false true).req) replay01 h
#print axioms reject01

end Cage70.Strip.Search
