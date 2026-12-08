import PositiveSmallBoolean
import Mathlib.Tactic.FinCases
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.MaximumCommonPrime.Positive

private theorem row_0 : (List.range 46).all (entryB 63) = true := by
  decide +kernel

private theorem row_1 : (List.range 46).all (entryB 64) = true := by
  decide +kernel

private theorem row_2 : (List.range 46).all (entryB 65) = true := by
  decide +kernel

private theorem row_3 : (List.range 46).all (entryB 66) = true := by
  decide +kernel

private theorem row_4 : (List.range 46).all (entryB 67) = true := by
  decide +kernel

private theorem row_5 : (List.range 46).all (entryB 68) = true := by
  decide +kernel

private theorem row_6 : (List.range 46).all (entryB 69) = true := by
  decide +kernel

theorem block_9 (a : Fin 7) (j : Fin 46) : Entry (63+a.val) j.val := by
  apply entryB_sound
  fin_cases a
  · exact (List.all_eq_true.mp row_0) j.val (List.mem_range.mpr j.isLt)
  · exact (List.all_eq_true.mp row_1) j.val (List.mem_range.mpr j.isLt)
  · exact (List.all_eq_true.mp row_2) j.val (List.mem_range.mpr j.isLt)
  · exact (List.all_eq_true.mp row_3) j.val (List.mem_range.mpr j.isLt)
  · exact (List.all_eq_true.mp row_4) j.val (List.mem_range.mpr j.isLt)
  · exact (List.all_eq_true.mp row_5) j.val (List.mem_range.mpr j.isLt)
  · exact (List.all_eq_true.mp row_6) j.val (List.mem_range.mpr j.isLt)

#print axioms block_9
end A154258.MaximumCommonPrime.Positive
