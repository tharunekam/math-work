import WitegRejectedCover
import WitegRejectedRow2633
import WitegRejectedRow2657
import WitegRejectedRow2677
import WitegRejectedRow2713
import WitegRejectedRow2741
import WitegRejectedRow2789
import WitegRejectedRow2801
import WitegRejectedRow2833
import WitegRejectedRow2837
import WitegRejectedRow2861
import WitegRejectedRow2917
import WitegRejectedRow2953
import WitegRejectedRow2969
import WitegRejectedRow6397
import WitegRejectedRow18917
import WitegRejectedRow4513
namespace WitegFirstOrdinaryBlock
open WitegForest WitegRejectedCover
theorem firstThirteen : RowProofs .ordinary (ordinaryRows.take 13) :=
  ⟨WitegRow2633.rejected, WitegRow2657.rejected, WitegRow2677.rejected, WitegRow2713.rejected, WitegRow2741.rejected, WitegRow2789.rejected, WitegRow2801.rejected, WitegRow2833.rejected, WitegRow2837.rejected, WitegRow2861.rejected, WitegRow2917.rejected, WitegRow2953.rejected, WitegRow2969.rejected, trivial⟩
#print axioms firstThirteen
theorem threeCompact : RowProofs .ordinary [6397,18917,4513] :=
  ⟨WitegRow6397.rejected, WitegRow18917.rejected, WitegRow4513.rejected, trivial⟩
#print axioms threeCompact
end WitegFirstOrdinaryBlock
