module
public import DescentLight5375
public import ProjectionReducedFinish
import DescentNumeric5375
import DescentCases5375
public section
namespace Erdos132.Coverage.DescentStep.R5375
open Erdos132.Coverage Erdos132.Coverage.ProjectionReducedFinish Erdos132.Coverage.Catalogue Erdos132.Coverage.TriangleJoin
variable [hc : DescentLight.R5375.Cert]
include hc
theorem step (t : Triple) : Step (5375 : Id) t :=
  DescentCases.R5375.of_rows DescentNumeric.R5375.singles DescentNumeric.R5375.pairs t
end Erdos132.Coverage.DescentStep.R5375
#print axioms Erdos132.Coverage.DescentStep.R5375.step
