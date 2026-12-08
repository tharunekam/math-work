prelude
import CappedDenominatorNorm
import AxisWitness08
import AxisWitness09
import AxisWitness10
import AxisWitness11
import AxisWitness12
import AxisWitness13
import AxisWitness14
import AxisWitness15

namespace Erdos132.CappedSparseRows.DenominatorNorm
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem page08 : AxisWitness08.certificates.all check = true := by decide +kernel
theorem page09 : AxisWitness09.certificates.all check = true := by decide +kernel
theorem page10 : AxisWitness10.certificates.all check = true := by decide +kernel
theorem page11 : AxisWitness11.certificates.all check = true := by decide +kernel
theorem page12 : AxisWitness12.certificates.all check = true := by decide +kernel
theorem page13 : AxisWitness13.certificates.all check = true := by decide +kernel
theorem page14 : AxisWitness14.certificates.all check = true := by decide +kernel
theorem page15 : AxisWitness15.certificates.all check = true := by decide +kernel

end Erdos132.CappedSparseRows.DenominatorNorm
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page08
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page09
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page10
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page11
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page12
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page13
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page14
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page15
