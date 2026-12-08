import SpentCheck0
import SpentCheck1
import SpentCheck2
import SpentCheck3
namespace PentominoSpent
theorem checked (p q : Fin 4) : validate (depths p.val q.val) p.val q.val (accepts p.val q.val)=true := by
  fin_cases p <;> fin_cases q
  · exact checked_0_0
  · exact checked_0_1
  · exact checked_0_2
  · exact checked_0_3
  · exact checked_1_0
  · exact checked_1_1
  · exact checked_1_2
  · exact checked_1_3
  · exact checked_2_0
  · exact checked_2_1
  · exact checked_2_2
  · exact checked_2_3
  · exact checked_3_0
  · exact checked_3_1
  · exact checked_3_2
  · exact checked_3_3
end PentominoSpent
#print axioms PentominoSpent.checked
