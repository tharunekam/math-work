import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep198 (A : Finset Point) (hA : IsPalette false A {1,2,3,4}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,4}) 729 9 (neighbors false {1,2,3,4}) = false := by decide
  exact of_search false {1,2,3,4} A hA h

theorem rep199 (A : Finset Point) (hA : IsPalette false A {1,2,3,6}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,6}) 729 9 (neighbors false {1,2,3,6}) = false := by decide
  exact of_search false {1,2,3,6} A hA h

theorem rep200 (A : Finset Point) (hA : IsPalette false A {1,2,3,7}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,7}) 729 9 (neighbors false {1,2,3,7}) = false := by decide
  exact of_search false {1,2,3,7} A hA h

theorem rep201 (A : Finset Point) (hA : IsPalette false A {1,2,3,9}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,9}) 729 9 (neighbors false {1,2,3,9}) = false := by decide
  exact of_search false {1,2,3,9} A hA h

theorem rep202 (A : Finset Point) (hA : IsPalette false A {1,2,3,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,10}) 729 9 (neighbors false {1,2,3,10}) = false := by decide
  exact of_search false {1,2,3,10} A hA h

theorem rep203 (A : Finset Point) (hA : IsPalette false A {1,2,3,11}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,11}) 729 9 (neighbors false {1,2,3,11}) = false := by decide
  exact of_search false {1,2,3,11} A hA h

theorem rep204 (A : Finset Point) (hA : IsPalette false A {1,2,3,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,12}) 729 9 (neighbors false {1,2,3,12}) = false := by decide
  exact of_search false {1,2,3,12} A hA h

theorem rep205 (A : Finset Point) (hA : IsPalette false A {1,2,3,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,13}) 729 9 (neighbors false {1,2,3,13}) = false := by decide
  exact of_search false {1,2,3,13} A hA h

theorem rep206 (A : Finset Point) (hA : IsPalette false A {1,2,3,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,14}) 729 9 (neighbors false {1,2,3,14}) = false := by decide
  exact of_search false {1,2,3,14} A hA h

theorem rep207 (A : Finset Point) (hA : IsPalette false A {1,2,3,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,15}) 729 9 (neighbors false {1,2,3,15}) = false := by decide
  exact of_search false {1,2,3,15} A hA h

theorem rep208 (A : Finset Point) (hA : IsPalette false A {1,2,3,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,16}) 729 9 (neighbors false {1,2,3,16}) = false := by decide
  exact of_search false {1,2,3,16} A hA h

theorem rep209 (A : Finset Point) (hA : IsPalette false A {1,2,3,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,17}) 729 9 (neighbors false {1,2,3,17}) = false := by decide
  exact of_search false {1,2,3,17} A hA h

theorem rep210 (A : Finset Point) (hA : IsPalette false A {1,2,3,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,18}) 729 9 (neighbors false {1,2,3,18}) = false := by decide
  exact of_search false {1,2,3,18} A hA h

theorem rep211 (A : Finset Point) (hA : IsPalette false A {1,2,3,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,19}) 729 9 (neighbors false {1,2,3,19}) = false := by decide
  exact of_search false {1,2,3,19} A hA h

theorem rep212 (A : Finset Point) (hA : IsPalette false A {1,2,3,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,20}) 729 9 (neighbors false {1,2,3,20}) = false := by decide
  exact of_search false {1,2,3,20} A hA h

theorem rep213 (A : Finset Point) (hA : IsPalette false A {1,2,3,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,21}) 729 9 (neighbors false {1,2,3,21}) = false := by decide
  exact of_search false {1,2,3,21} A hA h

theorem rep214 (A : Finset Point) (hA : IsPalette false A {1,2,3,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,22}) 729 9 (neighbors false {1,2,3,22}) = false := by decide
  exact of_search false {1,2,3,22} A hA h

theorem rep215 (A : Finset Point) (hA : IsPalette false A {1,2,3,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,23}) 729 9 (neighbors false {1,2,3,23}) = false := by decide
  exact of_search false {1,2,3,23} A hA h

theorem rep216 (A : Finset Point) (hA : IsPalette false A {1,2,3,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,24}) 729 9 (neighbors false {1,2,3,24}) = false := by decide
  exact of_search false {1,2,3,24} A hA h

theorem rep217 (A : Finset Point) (hA : IsPalette false A {1,2,3,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,25}) 729 9 (neighbors false {1,2,3,25}) = false := by decide
  exact of_search false {1,2,3,25} A hA h

theorem rep218 (A : Finset Point) (hA : IsPalette false A {1,2,3,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,3,26}) 729 9 (neighbors false {1,2,3,26}) = false := by decide
  exact of_search false {1,2,3,26} A hA h

theorem rep219 (A : Finset Point) (hA : IsPalette false A {1,2,9,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,10}) 729 9 (neighbors false {1,2,9,10}) = false := by decide
  exact of_search false {1,2,9,10} A hA h

theorem rep220 (A : Finset Point) (hA : IsPalette false A {1,2,9,11}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,11}) 729 9 (neighbors false {1,2,9,11}) = false := by decide
  exact of_search false {1,2,9,11} A hA h

theorem rep221 (A : Finset Point) (hA : IsPalette false A {1,2,9,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,12}) 729 9 (neighbors false {1,2,9,12}) = false := by decide
  exact of_search false {1,2,9,12} A hA h

theorem rep222 (A : Finset Point) (hA : IsPalette false A {1,2,9,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,13}) 729 9 (neighbors false {1,2,9,13}) = false := by decide
  exact of_search false {1,2,9,13} A hA h

theorem rep223 (A : Finset Point) (hA : IsPalette false A {1,2,9,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,14}) 729 9 (neighbors false {1,2,9,14}) = false := by decide
  exact of_search false {1,2,9,14} A hA h

theorem rep224 (A : Finset Point) (hA : IsPalette false A {1,2,9,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,15}) 729 9 (neighbors false {1,2,9,15}) = false := by decide
  exact of_search false {1,2,9,15} A hA h

theorem rep225 (A : Finset Point) (hA : IsPalette false A {1,2,9,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,17}) 729 9 (neighbors false {1,2,9,17}) = false := by decide
  exact of_search false {1,2,9,17} A hA h

theorem rep226 (A : Finset Point) (hA : IsPalette false A {1,2,9,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,18}) 729 9 (neighbors false {1,2,9,18}) = false := by decide
  exact of_search false {1,2,9,18} A hA h

theorem rep227 (A : Finset Point) (hA : IsPalette false A {1,2,9,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,19}) 729 9 (neighbors false {1,2,9,19}) = false := by decide
  exact of_search false {1,2,9,19} A hA h

theorem rep228 (A : Finset Point) (hA : IsPalette false A {1,2,9,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,20}) 729 9 (neighbors false {1,2,9,20}) = false := by decide
  exact of_search false {1,2,9,20} A hA h

theorem rep229 (A : Finset Point) (hA : IsPalette false A {1,2,9,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,21}) 729 9 (neighbors false {1,2,9,21}) = false := by decide
  exact of_search false {1,2,9,21} A hA h

theorem rep230 (A : Finset Point) (hA : IsPalette false A {1,2,9,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,22}) 729 9 (neighbors false {1,2,9,22}) = false := by decide
  exact of_search false {1,2,9,22} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep198
#print axioms W50.F27FourPalette.rep199
#print axioms W50.F27FourPalette.rep200
#print axioms W50.F27FourPalette.rep201
#print axioms W50.F27FourPalette.rep202
#print axioms W50.F27FourPalette.rep203
#print axioms W50.F27FourPalette.rep204
#print axioms W50.F27FourPalette.rep205
#print axioms W50.F27FourPalette.rep206
#print axioms W50.F27FourPalette.rep207
#print axioms W50.F27FourPalette.rep208
#print axioms W50.F27FourPalette.rep209
#print axioms W50.F27FourPalette.rep210
#print axioms W50.F27FourPalette.rep211
#print axioms W50.F27FourPalette.rep212
#print axioms W50.F27FourPalette.rep213
#print axioms W50.F27FourPalette.rep214
#print axioms W50.F27FourPalette.rep215
#print axioms W50.F27FourPalette.rep216
#print axioms W50.F27FourPalette.rep217
#print axioms W50.F27FourPalette.rep218
#print axioms W50.F27FourPalette.rep219
#print axioms W50.F27FourPalette.rep220
#print axioms W50.F27FourPalette.rep221
#print axioms W50.F27FourPalette.rep222
#print axioms W50.F27FourPalette.rep223
#print axioms W50.F27FourPalette.rep224
#print axioms W50.F27FourPalette.rep225
#print axioms W50.F27FourPalette.rep226
#print axioms W50.F27FourPalette.rep227
#print axioms W50.F27FourPalette.rep228
#print axioms W50.F27FourPalette.rep229
#print axioms W50.F27FourPalette.rep230
