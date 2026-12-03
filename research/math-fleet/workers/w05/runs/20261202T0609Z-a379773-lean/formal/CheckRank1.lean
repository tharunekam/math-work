import FiniteRows
import Bank

namespace A379773.FiniteBox

theorem run_1_2 : fast FiniteBank.oracle 2 0 frames1 2 12 1 1 1 = true := by
  decide +kernel

theorem run_1_3 : fast FiniteBank.oracle 3 0 frames1 3 24 1 1 1 = true := by
  decide +kernel

theorem run_1_4 : fast FiniteBank.oracle 4 0 frames1 4 48 1 1 1 = true := by
  decide +kernel

theorem run_1_5 : fast FiniteBank.oracle 5 0 frames1 5 96 1 1 1 = true := by
  decide +kernel

theorem run_1_6 : fast FiniteBank.oracle 6 0 frames1 6 192 1 1 1 = true := by
  decide +kernel

theorem run_1_7 : fast FiniteBank.oracle 7 0 frames1 7 384 1 1 1 = true := by
  decide +kernel

theorem run_1_8 : fast FiniteBank.oracle 8 0 frames1 8 768 1 1 1 = true := by
  decide +kernel

theorem run_1_9 : fast FiniteBank.oracle 9 0 frames1 9 1536 1 1 1 = true := by
  decide +kernel

end A379773.FiniteBox
