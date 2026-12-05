import Palette432Dispatch
import ThreeFourSixAvoid
import SevenFiniteAll

namespace EricksonFamily

/-- Each of the 432 indicated counts is avoided by some exact coloring
for every greater finite number of colors. -/
theorem avoid_four_six_targets {c m : Nat} (hm : m∈FourSix.targets) (mc : m<c) :
    ¬OMA.S_opg_exact_colorings_of_graphs.P c m :=
  Erickson432.dispatch (Q:=fun c m => ¬OMA.S_opg_exact_colorings_of_graphs.P c m)
    all_shifted_palettes ThreeFourSix.avoid_sixteen FourSix.avoids
    EricksonSevenFinite.homogeneous_avoids hm mc

end EricksonFamily
