import PackedCaseCore
namespace Erdos132.FiveColourPacking.Pilot
open Erdos132.ReflectedPattern
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def six79 : Certificate := {word:=17815675339264,scale:=3,factors:=[(0,0),(0,0),(2,4)],terms:=[(69284368,[(1,1)]),(87110160,[(1,1)])]}
theorem six79_checked : caseChecked 6 5 six79 = true := by decide +kernel
#print axioms Erdos132.FiveColourPacking.Pilot.six79_checked

def five229 : Certificate := {word:=613226120,scale:=6,factors:=[(0,0),(4,0),(4,0)],terms:=[(52507152,[(1,1)]),(69288464,[(1,1)]),(70337296,[(1,1)]),(69284368,[(1,-2)]),(70332944,[(1,2)]),(70337040,[(1,-2)])]}
theorem five229_checked : caseChecked 5 5 five229 = true := by decide +kernel
#print axioms Erdos132.FiveColourPacking.Pilot.five229_checked

def seven2371 : Certificate := {word:=3968955597128762432,scale:=284,factors:=[(0,0),(0,0),(0,0)],terms:=[(69288464,[(1,496)]),(86069776,[(1,-421)]),(102851088,[(1,3)]),(103899920,[(1,-7)]),(102838800,[(1,59)]),(70332944,[(1,-716)]),(87110160,[(1,775)]),(104935952,[(1,-964)]),(105984528,[(1,961)])]}
theorem seven2371_checked : caseChecked 7 5 seven2371 = true := by decide +kernel
#print axioms Erdos132.FiveColourPacking.Pilot.seven2371_checked
end Erdos132.FiveColourPacking.Pilot
