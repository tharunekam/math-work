import ReflectedBankCore

namespace Erdos132.ReflectedBank.FiveBank5Part0
open Erdos132.ReflectedPattern
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- Original signed release rows 87, 94, 116, 144, 158. -/
def bank : List Certificate := [
  {word:=612906048,scale:=4,factors:=[(4,0),(0,3),(1,4)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,-1)]),(70337296,[(1,1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(69284368,[(1,2)]),(70398480,[(1,2)])]},
  {word:=612971584,scale:=2,factors:=[(3,0),(4,0),(0,3),(0,4)],terms:=[(69288464,[(11,-1)]),(70402849,[(2,1)])]},
  {word:=445420616,scale:=2,factors:=[(0,0),(4,0),(0,5)],terms:=[(52507152,[(1,1)]),(69284368,[(1,-2)]),(70332944,[(1,2)])]},
  {word:=428713032,scale:=8,factors:=[(3,0),(0,5),(1,3),(1,5)],terms:=[(52507152,[(2,-2),(3,-2),(5,1),(7,1)]),(69288464,[(2,-1),(7,2),(11,-2)]),(70337296,[(2,1),(5,-2),(11,-2)]),(70402848,[(2,3),(3,-2),(5,2),(7,4)]),(70402849,[(2,1),(3,-2),(5,-2)]),(69284368,[(2,3),(3,-1),(7,1),(11,4)]),(70332944,[(2,-1),(3,5),(5,-1),(7,-4)])]},
  {word:=323891336,scale:=2,factors:=[(1,0),(3,0),(3,0),(0,3)],terms:=[(69288464,[(5,1)]),(70402848,[(7,-1)])]}]

theorem accepted : verified 5 5 bank = true := by decide +kernel

end Erdos132.ReflectedBank.FiveBank5Part0
#print axioms Erdos132.ReflectedBank.FiveBank5Part0.accepted
