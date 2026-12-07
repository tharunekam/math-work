import ReflectedBankCore

namespace Erdos132.ReflectedBank.FiveBank5Part1
open Erdos132.ReflectedPattern
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- Original signed release rows 168, 194, 195, 203, 210. -/
def bank : List Certificate := [
  {word:=563229320,scale:=2,factors:=[(1,0),(4,0),(0,5),(2,4)],terms:=[(69288464,[(11,-1)]),(70337296,[(3,1)]),(70402848,[(11,-1)]),(70402849,[(3,1)])]},
  {word:=311010440,scale:=2,factors:=[(2,0),(0,5),(1,4)],terms:=[(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)])]},
  {word:=613000328,scale:=4,factors:=[(4,0),(0,3),(1,4)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]},
  {word:=575222920,scale:=2,factors:=[(0,0),(1,0),(3,0),(4,0)],terms:=[(52507152,[(5,2),(11,-1)]),(69284368,[(5,-2)])]},
  {word:=577352840,scale:=4,factors:=[(3,0),(4,0),(0,3),(1,3)],terms:=[(52507152,[(2,1),(3,1),(5,-6),(7,1),(11,-2)]),(69288464,[(2,1),(3,1),(5,-6),(7,1),(11,4)]),(70337296,[(2,-1),(3,1),(7,3)]),(70402848,[(2,1),(3,-1),(7,3)]),(70402849,[(2,-1),(3,-1),(7,-1)]),(69284368,[(2,-2),(3,-2),(5,12),(7,-2),(11,-2)])]}]

theorem accepted : verified 5 5 bank = true := by decide +kernel

end Erdos132.ReflectedBank.FiveBank5Part1
#print axioms Erdos132.ReflectedBank.FiveBank5Part1.accepted
