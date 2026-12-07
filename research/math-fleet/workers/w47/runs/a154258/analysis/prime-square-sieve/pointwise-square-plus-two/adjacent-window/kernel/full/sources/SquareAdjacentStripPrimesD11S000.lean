import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD10S000

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p1305651307613 : Nat.Prime 1305651307613 :=
  certified 1305651307613 2 41 [2, 2, 326412826903]
    ⟨p2, p2, p326412826903⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
