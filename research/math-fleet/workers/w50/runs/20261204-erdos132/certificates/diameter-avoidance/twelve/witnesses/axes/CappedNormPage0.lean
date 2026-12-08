prelude
import CappedDenominatorNorm
import AxisWitness00
import AxisWitness01
import AxisWitness02
import AxisWitness03
import AxisWitness04
import AxisWitness05
import AxisWitness06
import AxisWitness07

namespace Erdos132.CappedSparseRows.DenominatorNorm
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem page00 : AxisWitness00.certificates.all check = true := by decide +kernel
theorem page01 : AxisWitness01.certificates.all check = true := by decide +kernel
theorem page02 : AxisWitness02.certificates.all check = true := by decide +kernel
theorem page03 : AxisWitness03.certificates.all check = true := by decide +kernel
theorem page04 : AxisWitness04.certificates.all check = true := by decide +kernel
theorem page05 : AxisWitness05.certificates.all check = true := by decide +kernel
theorem page06 : AxisWitness06.certificates.all check = true := by decide +kernel
theorem page07 : AxisWitness07.certificates.all check = true := by decide +kernel

end Erdos132.CappedSparseRows.DenominatorNorm
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page00
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page01
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page02
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page03
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page04
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page05
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page06
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page07
