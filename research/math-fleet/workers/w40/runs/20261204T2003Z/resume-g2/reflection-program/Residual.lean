import BranchCheck
namespace W40Residual
open W40BranchProgram W40PairData W40Coloring W40Reflection W40Rules
def program : Program := (.split [35744,35745,35746,35747,13572,14009,14011,21681,26735,16266,16981,17807,35611,14286,14316,27055,3648,18945,18948,26977,35599,26731,27019,17922,32870,33435,26960,27056,19088,32812,33323,26976,32923,6795,17063,17067,17090,26741,35005,32858,35002,32811,35044,32827,12162,21169,17146,17641,7132,18928,33794,33751,33826,16945,32889] (color 9 10 11, false) (.leaf [26761,35602,17069,17588,18897,32927,31607,18368,31542,35636,35621,35637,21550,33551,27007,31548,26982] 27008) (.split [17571,18361,18874,31605,32926,31542,17070,31550] (color 12 13 15, true) (.leaf [35689,35681,35688,18887,35059,35307,35003,35292,35052,35322,21552,33553,10108,27007,9880,26982,31548] 27008) (.leaf [21550,33551,27007,31548,26982] 27008)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem verified : check (cube 15) (cube 52) program = true := by decide +kernel
theorem pair15_52 {h : Coloring} (hl : Holds h (cube 15)) (hr : Holds (mirror h) (cube 52)) : Target h := W40BranchProgram.target verified hl hr
theorem pair52_15 {h : Coloring} (hl : Holds h (cube 52)) (hr : Holds (mirror h) (cube 15)) : Target h := by
  apply target_mirror h
  exact pair15_52 hr (by simpa only [mirror_twice] using hl)
end W40Residual
#print axioms W40Residual.verified
#print axioms W40Residual.pair15_52
#print axioms W40Residual.pair52_15
