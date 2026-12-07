import SixCaseCore

namespace Erdos132.SixPacking.Pilot4
open Erdos132.ReflectedPattern (Certificate)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case5_0 : Certificate := {word:=330183816,scale:=2,factors:=[(2,0),(3,0),(0,6),(1,5)],terms:=[(69288464,[(5,1)]),(70337296,[(7,-1)]),(70402848,[(7,-1)]),(70402849,[(5,1)])]}

theorem case5_0_ok : caseChecked 5 6 case5_0=true := by decide +kernel
#print axioms case5_0_ok

def case5_4 : Certificate := {word:=726484616,scale:=2,factors:=[(0,0),(1,0),(4,0),(5,0)],terms:=[(52507152,[(5,1),(13,-1)]),(69288464,[(5,1)]),(69284368,[(5,-2)])]}

theorem case5_4_ok : caseChecked 5 6 case5_4=true := by decide +kernel
#print axioms case5_4_ok

def case6_9 : Certificate := {word:=24217175724032,scale:=24,factors:=[(2,0),(2,0),(2,4),(2,4)],terms:=[(52507152,[(2,-4),(3,-11),(7,28),(11,-12)]),(69288464,[(2,39),(5,60),(7,-12)]),(86069776,[(2,-36),(5,-24)]),(87118608,[(2,-24)]),(87184160,[(2,36)]),(70402849,[(2,-39),(5,-6),(7,12)]),(87184161,[(2,-12)]),(69284368,[(2,24),(11,-24)]),(86061584,[(5,-40),(7,24)]),(70332944,[(3,-12)]),(87110160,[(7,-24)])]}

theorem case6_9_ok : caseChecked 6 6 case6_9=true := by decide +kernel
#print axioms case6_9_ok

end Erdos132.SixPacking.Pilot4
