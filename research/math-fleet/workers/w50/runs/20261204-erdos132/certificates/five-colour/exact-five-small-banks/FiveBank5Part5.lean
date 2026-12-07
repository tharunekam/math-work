import ReflectedBankCore

namespace Erdos132.ReflectedBank.FiveBank5Part5
open Erdos132.ReflectedPattern
set_option maxRecDepth 250000
set_option maxHeartbeats 0

/-- Original signed release rows 251, 260, 261, 266, 267. -/
def bank : List Certificate := [
  {word:=590489224,scale:=4,factors:=[(4,0),(0,2),(1,4)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]},
  {word:=613234312,scale:=4,factors:=[(4,0),(0,3),(1,4)],terms:=[(52507152,[(1,1)]),(69288464,[(1,-1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70337040,[(1,2)]),(70402576,[(1,-2)])]},
  {word:=613496456,scale:=4,factors:=[(4,0),(0,3),(1,5)],terms:=[(52507152,[(1,1)]),(69288464,[(1,-1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70337040,[(1,2)]),(70402576,[(1,-2)])]},
  {word:=458049160,scale:=2,factors:=[(0,0),(1,0),(4,0)],terms:=[(52507152,[(1,1)]),(69284368,[(1,-2)])]},
  {word:=592266888,scale:=2,factors:=[(0,0),(1,0),(4,0),(4,0)],terms:=[(52507152,[(5,1),(11,-1)]),(69288464,[(5,1)]),(69284368,[(5,-2)])]}]

theorem accepted : verified 5 5 bank = true := by decide +kernel

end Erdos132.ReflectedBank.FiveBank5Part5
#print axioms Erdos132.ReflectedBank.FiveBank5Part5.accepted
