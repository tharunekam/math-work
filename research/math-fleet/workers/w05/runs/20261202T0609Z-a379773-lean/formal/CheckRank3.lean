import FiniteRows
import Bank

namespace A379773.FiniteBox

theorem run_3_2 : fast FiniteBank.oracle 2 2 frames3 2 175 1 1 1 = true := by
  decide +kernel

theorem run_3_3 : fast FiniteBank.oracle 3 2 frames3 3 875 1 1 1 = true := by
  decide +kernel

theorem run_3_4 : fast FiniteBank.oracle 4 2 frames3 4 4375 1 1 1 = true := by
  decide +kernel

theorem run_3_5 : fast FiniteBank.oracle 5 2 frames3 5 21875 1 1 1 = true := by
  decide +kernel

theorem run_3_6 : fast FiniteBank.oracle 6 2 frames3 6 109375 1 1 1 = true := by
  decide +kernel

theorem run_3_7 : fast FiniteBank.oracle 7 2 frames3 7 546875 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox
