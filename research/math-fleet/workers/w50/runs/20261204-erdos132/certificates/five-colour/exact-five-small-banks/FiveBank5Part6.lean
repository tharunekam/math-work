import ReflectedBankCore

namespace Erdos132.ReflectedBank.FiveBank5Part6
open Erdos132.ReflectedPattern
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- Original signed release rows 269, 270, 271. -/
def bank : List Certificate := [
  {word:=338282120,scale:=2,factors:=[(0,0),(0,3),(1,5)],terms:=[(52507152,[(1,-2)]),(69288464,[(1,3)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(69284368,[(1,-1)]),(70332944,[(1,-1)]),(70398480,[(1,-1)]),(70337040,[(1,-2)]),(70402576,[(1,1)])]},
  {word:=472499848,scale:=2,factors:=[(2,0),(2,0),(1,5)],terms:=[(70402848,[(1,1)]),(70402849,[(1,-1)])]},
  {word:=175261320,scale:=4,factors:=[(1,0),(0,5),(0,5)],terms:=[(52507152,[(1,1)]),(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402849,[(1,1)]),(69284368,[(1,-2)]),(70332944,[(1,2)]),(70398480,[(1,-1)]),(70337040,[(1,-2)]),(70402576,[(1,1)])]}]

theorem accepted : verified 5 5 bank = true := by decide +kernel

end Erdos132.ReflectedBank.FiveBank5Part6
#print axioms Erdos132.ReflectedBank.FiveBank5Part6.accepted
