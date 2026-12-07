import Regular14EqualityRow00
import Regular14EqualityRow01
import Regular14EqualityRow02
import Regular14EqualityRow03
import Regular14EqualityRow04
import Regular14EqualityRow05
import Regular14EqualityRow06
import Regular14EqualityRow07
import Regular14EqualityRow10
import Regular14EqualityRow11
import Regular14EqualityRow12
import Regular14EqualityRow13
import Regular14EqualityRow14
import Regular14EqualityRow15
import Regular14EqualityRow16
import Mathlib.Tactic

namespace Erdos132.RegularFourteenEqualityTable

private theorem check_0_0 (j : Fin 8) : check 0 0 j.val=true := by
  fin_cases j <;> first | exact row_0_0_0 | exact row_0_0_1 | exact row_0_0_2 | exact row_0_0_3 | exact row_0_0_4 | exact row_0_0_5 | exact row_0_0_6 | exact row_0_0_7

private theorem check_0_1 (j : Fin 8) : check 0 1 j.val=true := by
  fin_cases j <;> first | exact row_0_1_0 | exact row_0_1_1 | exact row_0_1_2 | exact row_0_1_3 | exact row_0_1_4 | exact row_0_1_5 | exact row_0_1_6 | exact row_0_1_7

private theorem check_0_2 (j : Fin 8) : check 0 2 j.val=true := by
  fin_cases j <;> first | exact row_0_2_0 | exact row_0_2_1 | exact row_0_2_2 | exact row_0_2_3 | exact row_0_2_4 | exact row_0_2_5 | exact row_0_2_6 | exact row_0_2_7

private theorem check_0_3 (j : Fin 8) : check 0 3 j.val=true := by
  fin_cases j <;> first | exact row_0_3_0 | exact row_0_3_1 | exact row_0_3_2 | exact row_0_3_3 | exact row_0_3_4 | exact row_0_3_5 | exact row_0_3_6 | exact row_0_3_7

private theorem check_0_4 (j : Fin 8) : check 0 4 j.val=true := by
  fin_cases j <;> first | exact row_0_4_0 | exact row_0_4_1 | exact row_0_4_2 | exact row_0_4_3 | exact row_0_4_4 | exact row_0_4_5 | exact row_0_4_6 | exact row_0_4_7

private theorem check_0_5 (j : Fin 8) : check 0 5 j.val=true := by
  fin_cases j <;> first | exact row_0_5_0 | exact row_0_5_1 | exact row_0_5_2 | exact row_0_5_3 | exact row_0_5_4 | exact row_0_5_5 | exact row_0_5_6 | exact row_0_5_7

private theorem check_0_6 (j : Fin 8) : check 0 6 j.val=true := by
  fin_cases j <;> first | exact row_0_6_0 | exact row_0_6_1 | exact row_0_6_2 | exact row_0_6_3 | exact row_0_6_4 | exact row_0_6_5 | exact row_0_6_6 | exact row_0_6_7

private theorem check_0_7 (j : Fin 8) : check 0 7 j.val=true := by
  fin_cases j <;> first | exact row_0_7_0 | exact row_0_7_1 | exact row_0_7_2 | exact row_0_7_3 | exact row_0_7_4 | exact row_0_7_5 | exact row_0_7_6 | exact row_0_7_7

private theorem check_1_0 (j : Fin 8) : check 1 0 j.val=true := by
  fin_cases j <;> first | exact row_1_0_0 | exact row_1_0_1 | exact row_1_0_2 | exact row_1_0_3 | exact row_1_0_4 | exact row_1_0_5 | exact row_1_0_6 | exact row_1_0_7

private theorem check_1_1 (j : Fin 8) : check 1 1 j.val=true := by
  fin_cases j <;> first | exact row_1_1_0 | exact row_1_1_1 | exact row_1_1_2 | exact row_1_1_3 | exact row_1_1_4 | exact row_1_1_5 | exact row_1_1_6 | exact row_1_1_7

private theorem check_1_2 (j : Fin 8) : check 1 2 j.val=true := by
  fin_cases j <;> first | exact row_1_2_0 | exact row_1_2_1 | exact row_1_2_2 | exact row_1_2_3 | exact row_1_2_4 | exact row_1_2_5 | exact row_1_2_6 | exact row_1_2_7

private theorem check_1_3 (j : Fin 8) : check 1 3 j.val=true := by
  fin_cases j <;> first | exact row_1_3_0 | exact row_1_3_1 | exact row_1_3_2 | exact row_1_3_3 | exact row_1_3_4 | exact row_1_3_5 | exact row_1_3_6 | exact row_1_3_7

private theorem check_1_4 (j : Fin 8) : check 1 4 j.val=true := by
  fin_cases j <;> first | exact row_1_4_0 | exact row_1_4_1 | exact row_1_4_2 | exact row_1_4_3 | exact row_1_4_4 | exact row_1_4_5 | exact row_1_4_6 | exact row_1_4_7

private theorem check_1_5 (j : Fin 8) : check 1 5 j.val=true := by
  fin_cases j <;> first | exact row_1_5_0 | exact row_1_5_1 | exact row_1_5_2 | exact row_1_5_3 | exact row_1_5_4 | exact row_1_5_5 | exact row_1_5_6 | exact row_1_5_7

private theorem check_1_6 (j : Fin 8) : check 1 6 j.val=true := by
  fin_cases j <;> first | exact row_1_6_0 | exact row_1_6_1 | exact row_1_6_2 | exact row_1_6_3 | exact row_1_6_4 | exact row_1_6_5 | exact row_1_6_6 | exact row_1_6_7

theorem all_checked (v : Bool) (k : Fin (if v then 7 else 8)) (j : Fin 8) :
    check (if v then 1 else 0) k.val j.val=true := by
  cases v with
  | false => fin_cases k <;> first | exact check_0_0 j | exact check_0_1 j | exact check_0_2 j | exact check_0_3 j | exact check_0_4 j | exact check_0_5 j | exact check_0_6 j | exact check_0_7 j
  | true => fin_cases k <;> first | exact check_1_0 j | exact check_1_1 j | exact check_1_2 j | exact check_1_3 j | exact check_1_4 j | exact check_1_5 j | exact check_1_6 j

#print axioms all_checked

end Erdos132.RegularFourteenEqualityTable
