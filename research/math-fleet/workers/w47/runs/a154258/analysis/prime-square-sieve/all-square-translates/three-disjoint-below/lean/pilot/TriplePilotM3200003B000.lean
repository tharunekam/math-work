import AllSquareTriples
import TriplePilotP000

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TriplePilot
open A154258.AdjacentEight

theorem at3200003H2 : ThreeAt 3200003 2 :=
  of_triple ⟨2,5,4,10240019199997⟩ ⟨2,10,5,10240019199931⟩ ⟨2,7,7,10240019199829⟩ (by decide +kernel) p10240019199997 p10240019199931 p10240019199829
    (by decide +kernel) (by decide +kernel)

end A154258.AllSquareTriples.TriplePilot
