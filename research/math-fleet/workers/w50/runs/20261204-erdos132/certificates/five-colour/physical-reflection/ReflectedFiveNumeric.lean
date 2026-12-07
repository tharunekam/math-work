import ReflectedGramCore

namespace Erdos132.ReflectedFiveAudit
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0

/-- Original seven-site exact-five Gram rejection on zero-based release row 2371. -/
def datum : Certificate := {word:=3968955597128762432,scale:=284,factors:=[(0,0),(0,0),(0,0)],terms:=[(69288464,[(1,496)]),(86069776,[(1,-421)]),(102851088,[(1,3)]),(103899920,[(1,-7)]),(102838800,[(1,59)]),(70332944,[(1,-716)]),(87110160,[(1,775)]),(104935952,[(1,-964)]),(105984528,[(1,961)])]}

theorem checked_datum : checked 7 5 datum = true := by decide +kernel

end Erdos132.ReflectedFiveAudit
#print axioms Erdos132.ReflectedFiveAudit.checked_datum
