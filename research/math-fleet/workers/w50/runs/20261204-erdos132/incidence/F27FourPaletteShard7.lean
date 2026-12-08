import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep231 (A : Finset Point) (hA : IsPalette false A {1,2,9,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,23}) 729 9 (neighbors false {1,2,9,23}) = false := by decide
  exact of_search false {1,2,9,23} A hA h

theorem rep232 (A : Finset Point) (hA : IsPalette false A {1,2,9,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,24}) 729 9 (neighbors false {1,2,9,24}) = false := by decide
  exact of_search false {1,2,9,24} A hA h

theorem rep233 (A : Finset Point) (hA : IsPalette false A {1,2,9,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,9,25}) 729 9 (neighbors false {1,2,9,25}) = false := by decide
  exact of_search false {1,2,9,25} A hA h

theorem rep234 (A : Finset Point) (hA : IsPalette false A {1,2,10,11}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,10,11}) 729 9 (neighbors false {1,2,10,11}) = false := by decide
  exact of_search false {1,2,10,11} A hA h

theorem rep235 (A : Finset Point) (hA : IsPalette false A {1,2,10,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,10,12}) 729 9 (neighbors false {1,2,10,12}) = false := by decide
  exact of_search false {1,2,10,12} A hA h

theorem rep236 (A : Finset Point) (hA : IsPalette false A {1,2,10,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,10,14}) 729 9 (neighbors false {1,2,10,14}) = false := by decide
  exact of_search false {1,2,10,14} A hA h

theorem rep237 (A : Finset Point) (hA : IsPalette false A {1,2,10,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,10,15}) 729 9 (neighbors false {1,2,10,15}) = false := by decide
  exact of_search false {1,2,10,15} A hA h

theorem rep238 (A : Finset Point) (hA : IsPalette false A {1,2,10,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,10,19}) 729 9 (neighbors false {1,2,10,19}) = false := by decide
  exact of_search false {1,2,10,19} A hA h

theorem rep239 (A : Finset Point) (hA : IsPalette false A {1,2,10,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,10,21}) 729 9 (neighbors false {1,2,10,21}) = false := by decide
  exact of_search false {1,2,10,21} A hA h

theorem rep240 (A : Finset Point) (hA : IsPalette false A {1,2,10,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,10,22}) 729 9 (neighbors false {1,2,10,22}) = false := by decide
  exact of_search false {1,2,10,22} A hA h

theorem rep241 (A : Finset Point) (hA : IsPalette false A {1,2,10,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,10,24}) 729 9 (neighbors false {1,2,10,24}) = false := by decide
  exact of_search false {1,2,10,24} A hA h

theorem rep242 (A : Finset Point) (hA : IsPalette false A {1,2,11,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,11,12}) 729 9 (neighbors false {1,2,11,12}) = false := by decide
  exact of_search false {1,2,11,12} A hA h

theorem rep243 (A : Finset Point) (hA : IsPalette false A {1,2,11,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,2,11,21}) 729 9 (neighbors false {1,2,11,21}) = false := by decide
  exact of_search false {1,2,11,21} A hA h

theorem rep244 (A : Finset Point) (hA : IsPalette false A {1,3,4,5}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,5}) 729 9 (neighbors false {1,3,4,5}) = false := by decide
  exact of_search false {1,3,4,5} A hA h

theorem rep245 (A : Finset Point) (hA : IsPalette false A {1,3,4,7}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,7}) 729 9 (neighbors false {1,3,4,7}) = false := by decide
  exact of_search false {1,3,4,7} A hA h

theorem rep246 (A : Finset Point) (hA : IsPalette false A {1,3,4,9}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,9}) 729 9 (neighbors false {1,3,4,9}) = false := by decide
  exact of_search false {1,3,4,9} A hA h

theorem rep247 (A : Finset Point) (hA : IsPalette false A {1,3,4,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,10}) 729 9 (neighbors false {1,3,4,10}) = false := by decide
  exact of_search false {1,3,4,10} A hA h

theorem rep248 (A : Finset Point) (hA : IsPalette false A {1,3,4,11}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,11}) 729 9 (neighbors false {1,3,4,11}) = false := by decide
  exact of_search false {1,3,4,11} A hA h

theorem rep249 (A : Finset Point) (hA : IsPalette false A {1,3,4,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,12}) 729 9 (neighbors false {1,3,4,12}) = false := by decide
  exact of_search false {1,3,4,12} A hA h

theorem rep250 (A : Finset Point) (hA : IsPalette false A {1,3,4,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,13}) 729 9 (neighbors false {1,3,4,13}) = false := by decide
  exact of_search false {1,3,4,13} A hA h

theorem rep251 (A : Finset Point) (hA : IsPalette false A {1,3,4,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,14}) 729 9 (neighbors false {1,3,4,14}) = false := by decide
  exact of_search false {1,3,4,14} A hA h

theorem rep252 (A : Finset Point) (hA : IsPalette false A {1,3,4,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,15}) 729 9 (neighbors false {1,3,4,15}) = false := by decide
  exact of_search false {1,3,4,15} A hA h

theorem rep253 (A : Finset Point) (hA : IsPalette false A {1,3,4,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,16}) 729 9 (neighbors false {1,3,4,16}) = false := by decide
  exact of_search false {1,3,4,16} A hA h

theorem rep254 (A : Finset Point) (hA : IsPalette false A {1,3,4,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,17}) 729 9 (neighbors false {1,3,4,17}) = false := by decide
  exact of_search false {1,3,4,17} A hA h

theorem rep255 (A : Finset Point) (hA : IsPalette false A {1,3,4,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,18}) 729 9 (neighbors false {1,3,4,18}) = false := by decide
  exact of_search false {1,3,4,18} A hA h

theorem rep256 (A : Finset Point) (hA : IsPalette false A {1,3,4,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,19}) 729 9 (neighbors false {1,3,4,19}) = false := by decide
  exact of_search false {1,3,4,19} A hA h

theorem rep257 (A : Finset Point) (hA : IsPalette false A {1,3,4,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,20}) 729 9 (neighbors false {1,3,4,20}) = false := by decide
  exact of_search false {1,3,4,20} A hA h

theorem rep258 (A : Finset Point) (hA : IsPalette false A {1,3,4,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,21}) 729 9 (neighbors false {1,3,4,21}) = false := by decide
  exact of_search false {1,3,4,21} A hA h

theorem rep259 (A : Finset Point) (hA : IsPalette false A {1,3,4,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,22}) 729 9 (neighbors false {1,3,4,22}) = false := by decide
  exact of_search false {1,3,4,22} A hA h

theorem rep260 (A : Finset Point) (hA : IsPalette false A {1,3,4,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,23}) 729 9 (neighbors false {1,3,4,23}) = false := by decide
  exact of_search false {1,3,4,23} A hA h

theorem rep261 (A : Finset Point) (hA : IsPalette false A {1,3,4,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,24}) 729 9 (neighbors false {1,3,4,24}) = false := by decide
  exact of_search false {1,3,4,24} A hA h

theorem rep262 (A : Finset Point) (hA : IsPalette false A {1,3,4,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,25}) 729 9 (neighbors false {1,3,4,25}) = false := by decide
  exact of_search false {1,3,4,25} A hA h

theorem rep263 (A : Finset Point) (hA : IsPalette false A {1,3,4,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,4,26}) 729 9 (neighbors false {1,3,4,26}) = false := by decide
  exact of_search false {1,3,4,26} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep231
#print axioms W50.F27FourPalette.rep232
#print axioms W50.F27FourPalette.rep233
#print axioms W50.F27FourPalette.rep234
#print axioms W50.F27FourPalette.rep235
#print axioms W50.F27FourPalette.rep236
#print axioms W50.F27FourPalette.rep237
#print axioms W50.F27FourPalette.rep238
#print axioms W50.F27FourPalette.rep239
#print axioms W50.F27FourPalette.rep240
#print axioms W50.F27FourPalette.rep241
#print axioms W50.F27FourPalette.rep242
#print axioms W50.F27FourPalette.rep243
#print axioms W50.F27FourPalette.rep244
#print axioms W50.F27FourPalette.rep245
#print axioms W50.F27FourPalette.rep246
#print axioms W50.F27FourPalette.rep247
#print axioms W50.F27FourPalette.rep248
#print axioms W50.F27FourPalette.rep249
#print axioms W50.F27FourPalette.rep250
#print axioms W50.F27FourPalette.rep251
#print axioms W50.F27FourPalette.rep252
#print axioms W50.F27FourPalette.rep253
#print axioms W50.F27FourPalette.rep254
#print axioms W50.F27FourPalette.rep255
#print axioms W50.F27FourPalette.rep256
#print axioms W50.F27FourPalette.rep257
#print axioms W50.F27FourPalette.rep258
#print axioms W50.F27FourPalette.rep259
#print axioms W50.F27FourPalette.rep260
#print axioms W50.F27FourPalette.rep261
#print axioms W50.F27FourPalette.rep262
#print axioms W50.F27FourPalette.rep263
