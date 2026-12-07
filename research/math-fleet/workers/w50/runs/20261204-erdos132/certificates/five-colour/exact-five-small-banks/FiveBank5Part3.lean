import ReflectedBankCore

namespace Erdos132.ReflectedBank.FiveBank5Part3
open Erdos132.ReflectedPattern
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- Original signed release rows 228, 229, 233, 242, 243. -/
def bank : List Certificate := [
  {word:=177018504,scale:=2,factors:=[(0,0),(0,0),(4,0)],terms:=[(69288464,[(1,1)]),(70337296,[(1,1)]),(69284368,[(1,-2)]),(70332944,[(1,2)]),(70337040,[(1,-2)])]},
  {word:=613226120,scale:=6,factors:=[(0,0),(4,0),(4,0)],terms:=[(52507152,[(1,1)]),(69288464,[(1,1)]),(70337296,[(1,1)]),(69284368,[(1,-2)]),(70332944,[(1,2)]),(70337040,[(1,-2)])]},
  {word:=596682376,scale:=4,factors:=[(1,0),(0,5),(3,5)],terms:=[(52507152,[(1,1)]),(69288464,[(1,-1)]),(70337296,[(1,1)]),(70402848,[(1,1)]),(70402849,[(1,-1)]),(70332944,[(1,2)]),(70398480,[(1,-2)])]},
  {word:=613262984,scale:=4,factors:=[(4,0),(0,4),(1,4)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]},
  {word:=927368,scale:=4,factors:=[(0,0),(0,4),(1,5)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]}]

theorem accepted : verified 5 5 bank = true := by decide +kernel

end Erdos132.ReflectedBank.FiveBank5Part3
#print axioms Erdos132.ReflectedBank.FiveBank5Part3.accepted
