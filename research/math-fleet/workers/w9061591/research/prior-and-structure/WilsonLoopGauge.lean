import WilsonRectangleBoundary
import WilsonLoopTransport

noncomputable section
namespace W9061591.WilsonOrdered

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy

theorem rectangle_action_invariant {g : GaugeGroup} {l : ℕ+} (t : Site l → g.image)
    (U : Configuration g l) (x : Site l) (d : Directions) (w h : ℕ) :
    action (rectangle x d w h (WilsonGauge.transform t U)) = action (rectangle x d w h U) := by
  rw [rectangle_transform,action_conjugation]

end W9061591.WilsonOrdered
end
