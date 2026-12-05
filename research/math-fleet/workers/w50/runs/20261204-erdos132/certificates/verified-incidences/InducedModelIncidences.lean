module
public import InducedModelRows5359
public import InducedModelRows5375
public import InducedModelRows5391
public import InducedModelRows5407
public import InducedModelRows5423
public import InducedModelRows5439
public import InducedModelRows5455
public section
namespace Erdos132.Coverage.InducedModelIncidences
open InducedModelInterface
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem exact_incidence : Interval 5359 5469 := (join (join InducedModelRows5359.covered (join InducedModelRows5375.covered InducedModelRows5391.covered)) (join (join InducedModelRows5407.covered InducedModelRows5423.covered) (join InducedModelRows5439.covered InducedModelRows5455.covered)))
end Erdos132.Coverage.InducedModelIncidences
#print axioms Erdos132.Coverage.InducedModelIncidences.exact_incidence
