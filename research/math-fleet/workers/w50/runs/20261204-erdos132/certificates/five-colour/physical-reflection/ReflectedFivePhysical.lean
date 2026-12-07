import ReflectedGramSoundness
import ReflectedFiveNumeric
import PatternRestriction

namespace Erdos132.ReflectedFiveAudit
open Erdos132.ReflectedPattern Erdos132.PatternRestriction
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem excluded : ¬ Realizable (colour datum.word : Fin 7 → Fin 7 → Fin 5) := by
  rintro ⟨p,x,hp,hx,edge⟩
  apply excludes_realization (by decide : 5 ≤ 8) datum checked_datum p hp x hx edge
  decide +kernel

end Erdos132.ReflectedFiveAudit
#print axioms Erdos132.ReflectedFiveAudit.excluded
