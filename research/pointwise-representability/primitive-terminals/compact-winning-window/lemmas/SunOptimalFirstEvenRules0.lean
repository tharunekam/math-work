module
prelude
public import lemmas.SunOptimalFirstEvenData

@[expose] public section

namespace SunOptimalFirstEven
open SunOptimalWindow
set_option maxRecDepth 10000
theorem rule0 : valid 4 1 ⟨7,0,nine7,fiveSq7⟩ = true := rfl
theorem rule1 : valid 4 1 ⟨3,2,nine3,fiveSq3⟩ = true := rfl
theorem rule2 : valid 4 1 ⟨11,0,nine11,fiveSq11⟩ = true := rfl
theorem rule3 : valid 4 1 ⟨21,12,nine21,fiveSq21⟩ = true := rfl
theorem rule4 : valid 4 1 ⟨21,18,nine21,fiveSq21⟩ = true := rfl
theorem rule5 : valid 4 1 ⟨21,3,nine21,fiveSq21⟩ = true := rfl
theorem rule6 : valid 4 1 ⟨19,0,nine19,fiveSq19⟩ = true := rfl
theorem rule7 : valid 4 1 ⟨23,0,nine23,fiveSq23⟩ = true := rfl
theorem rule8 : valid 4 1 ⟨33,27,nine33,fiveSq33⟩ = true := rfl
theorem rule9 : valid 4 1 ⟨33,30,nine33,fiveSq33⟩ = true := rfl
theorem rule10 : valid 4 1 ⟨33,18,nine33,fiveSq33⟩ = true := rfl
theorem rule11 : valid 4 1 ⟨33,21,nine33,fiveSq33⟩ = true := rfl
theorem rule12 : valid 4 1 ⟨33,12,nine33,fiveSq33⟩ = true := rfl
theorem rule13 : valid 4 1 ⟨57,21,nine57,fiveSq57⟩ = true := rfl
theorem rule14 : valid 4 1 ⟨57,39,nine57,fiveSq57⟩ = true := rfl
theorem rule15 : valid 4 1 ⟨57,3,nine57,fiveSq57⟩ = true := rfl
theorem rule16 : valid 4 1 ⟨57,12,nine57,fiveSq57⟩ = true := rfl
theorem rule17 : valid 4 1 ⟨217,93,nine217,fiveSq217⟩ = true := rfl
theorem rule18 : valid 4 1 ⟨93,9,nine93,fiveSq93⟩ = true := rfl
theorem rule19 : valid 4 1 ⟨57,24,nine57,fiveSq57⟩ = true := rfl
theorem rule20 : valid 4 1 ⟨31,11,nine31,fiveSq31⟩ = true := rfl
theorem rule21 : valid 4 1 ⟨31,1,nine31,fiveSq31⟩ = true := rfl

end SunOptimalFirstEven
