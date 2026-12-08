import lemmas.ProjectiveMaskData

namespace SquareAdditiveSearch.ProjectiveMasks

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem batch8 : checked 8 = true := by decide +kernel

theorem batch9 : checked 9 = true := by decide +kernel

theorem batch10 : checked 10 = true := by decide +kernel

theorem batch11 : checked 11 = true := by decide +kernel

end SquareAdditiveSearch.ProjectiveMasks
