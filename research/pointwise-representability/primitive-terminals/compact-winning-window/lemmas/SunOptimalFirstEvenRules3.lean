module
prelude
public import lemmas.SunOptimalFirstEvenData

@[expose] public section

namespace SunOptimalFirstEven
open SunOptimalWindow
set_option maxRecDepth 10000
theorem rule66 : valid 4 1 ⟨341,307,nine341,fiveSq341⟩ = true := rfl
theorem rule67 : valid 4 1 ⟨2387,2364,nine2387,fiveSq2387⟩ = true := rfl

end SunOptimalFirstEven
