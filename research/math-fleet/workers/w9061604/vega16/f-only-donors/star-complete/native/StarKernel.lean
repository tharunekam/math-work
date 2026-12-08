import StarupperPre
import StarupperR0
import StarupperR1
import StarupperR2
import StarupperR3
import StarupperR4
import StarupperR5
import StarupperR6
import StarupperR7
import StarupperR8
import StarupperR9
import StarupperR10
import StarlowerPre
import StarlowerR0
import StarlowerR1
import StarlowerR2
import StarlowerR3
import StarlowerR4
import StarlowerR5
import StarlowerR6
import StarlowerR7
import StarlowerR8
import StarlowerR9
import StarlowerR10
import StarEleven
namespace W9061604StarKernel
set_option maxRecDepth 250000
set_option maxHeartbeats 0
theorem check_graph : validIndependentMasks = true := by decide +kernel
theorem check_upper : check true upperCell = true := by
  unfold check
  rw [upperPre, Bool.true_and]
  exact allEleven (rowOK true upperCell)
    upperR0 upperR1 upperR2 upperR3 upperR4 upperR5 upperR6 upperR7 upperR8 upperR9 upperR10
theorem check_lower : check false lowerCell = true := by
  unfold check
  rw [lowerPre, Bool.true_and]
  exact allEleven (rowOK false lowerCell)
    lowerR0 lowerR1 lowerR2 lowerR3 lowerR4 lowerR5 lowerR6 lowerR7 lowerR8 lowerR9 lowerR10
end W9061604StarKernel
