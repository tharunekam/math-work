import ReflectedBankCore

namespace Erdos132.ReflectedBank.FiveBank5Part4
open Erdos132.ReflectedPattern
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- Original signed release rows 244, 245, 246, 247, 248. -/
def bank : List Certificate := [
  {word:=302917256,scale:=4,factors:=[(0,0),(1,5),(2,4)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]},
  {word:=307111560,scale:=4,factors:=[(2,0),(0,4),(1,5)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]},
  {word:=458106504,scale:=2,factors:=[(2,0),(0,3),(1,5)],terms:=[(52507152,[(1,-1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]},
  {word:=460203656,scale:=4,factors:=[(3,0),(0,4),(1,5)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]},
  {word:=462300808,scale:=2,factors:=[(2,0),(0,5),(1,5)],terms:=[(52507152,[(1,-1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]}]

theorem accepted : verified 5 5 bank = true := by decide +kernel

end Erdos132.ReflectedBank.FiveBank5Part4
#print axioms Erdos132.ReflectedBank.FiveBank5Part4.accepted
