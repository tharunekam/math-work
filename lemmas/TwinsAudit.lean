import TwinsBuild
import TwinStarts

/-! # Audit all packed table identities with the kernel
The explicit tables are comparison data and are not needed in the
compact version of the argument. Session sess-20261210-0059-a615. -/
namespace Cage70.Twins

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem first_twins : packedSeed 0 = TwinSearch.starts.head! := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem all_twins : (List.finRange 174).map packedSeed = TwinSearch.starts := by
  decide +kernel

end Cage70.Twins
#print axioms Cage70.Twins.first_twins
#print axioms Cage70.Twins.all_twins
