import ReflectedBankCore

namespace Erdos132.ReflectedBank.FiveBank5Part2
open Erdos132.ReflectedPattern
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- Original signed release rows 214, 215, 217, 218, 227. -/
def bank : List Certificate := [
  {word:=462533768,scale:=4,factors:=[(3,0),(4,0),(0,2)],terms:=[(70337296,[(1,1)]),(70402848,[(1,-1)]),(70332944,[(1,1)]),(70398480,[(1,1)]),(70337040,[(1,-1)]),(70402576,[(1,-1)])]},
  {word:=328086664,scale:=2,factors:=[(2,0),(3,0),(0,5),(1,5)],terms:=[(69288464,[(5,1)]),(70337296,[(7,-1)]),(70402848,[(7,-1)]),(70402849,[(5,1)])]},
  {word:=460326536,scale:=2,factors:=[(1,0),(2,0),(3,0),(4,0)],terms:=[(52507152,[(7,-1)]),(70402848,[(2,1)]),(69284368,[(5,1)]),(70332944,[(3,-1)])]},
  {word:=460424840,scale:=2,factors:=[(1,0),(3,0),(4,0),(0,2)],terms:=[(69288464,[(7,1)]),(70402849,[(3,-1)])]},
  {word:=294459016,scale:=2,factors:=[(0,0),(0,0),(4,0)],terms:=[(69288464,[(1,1)]),(70337296,[(1,1)]),(69284368,[(1,-2)]),(70332944,[(1,2)]),(70337040,[(1,-2)])]}]

theorem accepted : verified 5 5 bank = true := by decide +kernel

end Erdos132.ReflectedBank.FiveBank5Part2
#print axioms Erdos132.ReflectedBank.FiveBank5Part2.accepted
