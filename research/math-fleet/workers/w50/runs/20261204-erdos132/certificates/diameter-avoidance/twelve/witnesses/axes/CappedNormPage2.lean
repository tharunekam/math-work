prelude
import CappedDenominatorNorm
import AxisWitness16
import AxisWitness17
import AxisWitness18
import AxisWitness19
import AxisWitness20
import AxisWitness21
import AxisWitness22

namespace Erdos132.CappedSparseRows.DenominatorNorm
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem page16 : AxisWitness16.certificates.all check = true := by decide +kernel
theorem page17 : AxisWitness17.certificates.all check = true := by decide +kernel
theorem page18 : AxisWitness18.certificates.all check = true := by decide +kernel
theorem page19 : AxisWitness19.certificates.all check = true := by decide +kernel
theorem page20 : AxisWitness20.certificates.all check = true := by decide +kernel
theorem page21 : AxisWitness21.certificates.all check = true := by decide +kernel
theorem page22 : AxisWitness22.certificates.all check = true := by decide +kernel

end Erdos132.CappedSparseRows.DenominatorNorm
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page16
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page17
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page18
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page19
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page20
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page21
#print axioms Erdos132.CappedSparseRows.DenominatorNorm.page22
