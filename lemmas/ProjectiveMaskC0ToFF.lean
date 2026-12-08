import lemmas.ProjectiveMaskData

namespace SquareAdditiveSearch.ProjectiveMasks

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem batch12 : checked 12 = true := by decide +kernel

theorem batch13 : checked 13 = true := by decide +kernel

theorem batch14 : checked 14 = true := by decide +kernel

theorem batch15 : checked 15 = true := by decide +kernel

end SquareAdditiveSearch.ProjectiveMasks
