import SquareStripPrimesD00S000
import SquareStripPrimesD10S000

namespace SunA154258.SquareCertificate
namespace LucasData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p573992145241 : Nat.Prime 573992145241 :=
  certified 573992145241 13 40 [2, 2, 2, 3, 5, 4783267877]
    ⟨p2, p2, p2, p3, p5, p4783267877⟩ (by decide +kernel)


end LucasData
end SunA154258.SquareCertificate
