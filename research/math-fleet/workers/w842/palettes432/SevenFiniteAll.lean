import SevenFiniteClassification
import SevenFiniteStock
import Shift

namespace EricksonFamily
open EricksonXorArithmetic
open OMA.S_opg_exact_colorings_of_graphs

/-- For each of the 77 indicated palette sizes and every greater finite palette,
there is an exact c-coloring of the countably infinite complete graph avoiding m. -/
theorem all_shifted_palettes {c m : Nat} (hm : m ∈ forbidden) (mc : m<c) : ¬P c m :=
  EricksonSevenFinite.dispatch (Q:=fun c m => ¬P c m)
    EricksonSevenFinite.homogeneous_avoids avoid_shift hm mc

#print axioms all_shifted_palettes
end EricksonFamily
