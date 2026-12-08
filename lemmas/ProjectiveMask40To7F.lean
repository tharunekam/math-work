import lemmas.ProjectiveMaskData

namespace SquareAdditiveSearch.ProjectiveMasks

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem batch4 : checked 4 = true := by decide +kernel

theorem batch5 : checked 5 = true := by decide +kernel

theorem batch6 : checked 6 = true := by decide +kernel

theorem batch7 : checked 7 = true := by decide +kernel

end SquareAdditiveSearch.ProjectiveMasks
