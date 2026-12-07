import PackedPhysical
import PackedPilot
import PatternRestriction

namespace Erdos132.FiveColourPacking.Pilot
open Erdos132.PatternRestriction
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem six79_impossible : ¬ Realizable (Physical.label six79.word : Fin 6 → Fin 6 → Fin 5) := by
  rintro ⟨p,x,hp,hx,edge⟩
  apply Physical.excludes_realization six79 six79_checked p hp x hx edge
  decide +kernel
#print axioms Erdos132.FiveColourPacking.Pilot.six79_impossible

theorem five229_impossible : ¬ Realizable (Physical.label five229.word : Fin 5 → Fin 5 → Fin 5) := by
  rintro ⟨p,x,hp,hx,edge⟩
  apply Physical.excludes_realization five229 five229_checked p hp x hx edge
  decide +kernel
#print axioms Erdos132.FiveColourPacking.Pilot.five229_impossible

theorem seven2371_impossible : ¬ Realizable (Physical.label seven2371.word : Fin 7 → Fin 7 → Fin 5) := by
  rintro ⟨p,x,hp,hx,edge⟩
  apply Physical.excludes_realization seven2371 seven2371_checked p hp x hx edge
  decide +kernel
#print axioms Erdos132.FiveColourPacking.Pilot.seven2371_impossible

end Erdos132.FiveColourPacking.Pilot
