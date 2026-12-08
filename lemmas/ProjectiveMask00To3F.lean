import lemmas.ProjectiveMaskData

namespace SquareAdditiveSearch.ProjectiveMasks

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem batch0 : checked 0 = true := by decide +kernel

theorem batch1 : checked 1 = true := by decide +kernel

theorem batch2 : checked 2 = true := by decide +kernel

theorem batch3 : checked 3 = true := by decide +kernel

end SquareAdditiveSearch.ProjectiveMasks
