import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep330 (A : Finset Point) (hA : IsPalette false A {1,3,13,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,13,24}) 729 9 (neighbors false {1,3,13,24}) = false := by decide
  exact of_search false {1,3,13,24} A hA h

theorem rep331 (A : Finset Point) (hA : IsPalette false A {1,3,13,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,13,25}) 729 9 (neighbors false {1,3,13,25}) = false := by decide
  exact of_search false {1,3,13,25} A hA h

theorem rep332 (A : Finset Point) (hA : IsPalette false A {1,3,14,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,14,15}) 729 9 (neighbors false {1,3,14,15}) = false := by decide
  exact of_search false {1,3,14,15} A hA h

theorem rep333 (A : Finset Point) (hA : IsPalette false A {1,3,14,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,14,16}) 729 9 (neighbors false {1,3,14,16}) = false := by decide
  exact of_search false {1,3,14,16} A hA h

theorem rep334 (A : Finset Point) (hA : IsPalette false A {1,3,14,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,14,18}) 729 9 (neighbors false {1,3,14,18}) = false := by decide
  exact of_search false {1,3,14,18} A hA h

theorem rep335 (A : Finset Point) (hA : IsPalette false A {1,3,14,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,14,19}) 729 9 (neighbors false {1,3,14,19}) = false := by decide
  exact of_search false {1,3,14,19} A hA h

theorem rep336 (A : Finset Point) (hA : IsPalette false A {1,3,14,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,14,20}) 729 9 (neighbors false {1,3,14,20}) = false := by decide
  exact of_search false {1,3,14,20} A hA h

theorem rep337 (A : Finset Point) (hA : IsPalette false A {1,3,14,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,14,21}) 729 9 (neighbors false {1,3,14,21}) = false := by decide
  exact of_search false {1,3,14,21} A hA h

theorem rep338 (A : Finset Point) (hA : IsPalette false A {1,3,14,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,14,26}) 729 9 (neighbors false {1,3,14,26}) = false := by decide
  exact of_search false {1,3,14,26} A hA h

theorem rep339 (A : Finset Point) (hA : IsPalette false A {1,3,15,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,15,20}) 729 9 (neighbors false {1,3,15,20}) = false := by decide
  exact of_search false {1,3,15,20} A hA h

theorem rep340 (A : Finset Point) (hA : IsPalette false A {1,3,16,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,16,17}) 729 9 (neighbors false {1,3,16,17}) = false := by decide
  exact of_search false {1,3,16,17} A hA h

theorem rep341 (A : Finset Point) (hA : IsPalette false A {1,3,16,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,16,18}) 729 9 (neighbors false {1,3,16,18}) = false := by decide
  exact of_search false {1,3,16,18} A hA h

theorem rep342 (A : Finset Point) (hA : IsPalette false A {1,3,16,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,16,19}) 729 9 (neighbors false {1,3,16,19}) = false := by decide
  exact of_search false {1,3,16,19} A hA h

theorem rep343 (A : Finset Point) (hA : IsPalette false A {1,3,16,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,16,20}) 729 9 (neighbors false {1,3,16,20}) = false := by decide
  exact of_search false {1,3,16,20} A hA h

theorem rep344 (A : Finset Point) (hA : IsPalette false A {1,3,16,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,16,21}) 729 9 (neighbors false {1,3,16,21}) = false := by decide
  exact of_search false {1,3,16,21} A hA h

theorem rep345 (A : Finset Point) (hA : IsPalette false A {1,3,16,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,16,24}) 729 9 (neighbors false {1,3,16,24}) = false := by decide
  exact of_search false {1,3,16,24} A hA h

theorem rep346 (A : Finset Point) (hA : IsPalette false A {1,3,16,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,16,25}) 729 9 (neighbors false {1,3,16,25}) = false := by decide
  exact of_search false {1,3,16,25} A hA h

theorem rep347 (A : Finset Point) (hA : IsPalette false A {1,3,16,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,16,26}) 729 9 (neighbors false {1,3,16,26}) = false := by decide
  exact of_search false {1,3,16,26} A hA h

theorem rep348 (A : Finset Point) (hA : IsPalette false A {1,3,17,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,17,20}) 729 9 (neighbors false {1,3,17,20}) = false := by decide
  exact of_search false {1,3,17,20} A hA h

theorem rep349 (A : Finset Point) (hA : IsPalette false A {1,3,17,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,17,23}) 729 9 (neighbors false {1,3,17,23}) = false := by decide
  exact of_search false {1,3,17,23} A hA h

theorem rep350 (A : Finset Point) (hA : IsPalette false A {1,3,17,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,17,24}) 729 9 (neighbors false {1,3,17,24}) = false := by decide
  exact of_search false {1,3,17,24} A hA h

theorem rep351 (A : Finset Point) (hA : IsPalette false A {1,3,17,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,17,25}) 729 9 (neighbors false {1,3,17,25}) = false := by decide
  exact of_search false {1,3,17,25} A hA h

theorem rep352 (A : Finset Point) (hA : IsPalette false A {1,3,17,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,17,26}) 729 9 (neighbors false {1,3,17,26}) = false := by decide
  exact of_search false {1,3,17,26} A hA h

theorem rep353 (A : Finset Point) (hA : IsPalette false A {1,3,18,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,18,20}) 729 9 (neighbors false {1,3,18,20}) = false := by decide
  exact of_search false {1,3,18,20} A hA h

theorem rep354 (A : Finset Point) (hA : IsPalette false A {1,3,18,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,18,21}) 729 9 (neighbors false {1,3,18,21}) = false := by decide
  exact of_search false {1,3,18,21} A hA h

theorem rep355 (A : Finset Point) (hA : IsPalette false A {1,3,18,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,18,24}) 729 9 (neighbors false {1,3,18,24}) = false := by decide
  exact of_search false {1,3,18,24} A hA h

theorem rep356 (A : Finset Point) (hA : IsPalette false A {1,3,18,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,18,25}) 729 9 (neighbors false {1,3,18,25}) = false := by decide
  exact of_search false {1,3,18,25} A hA h

theorem rep357 (A : Finset Point) (hA : IsPalette false A {1,3,19,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,19,20}) 729 9 (neighbors false {1,3,19,20}) = false := by decide
  exact of_search false {1,3,19,20} A hA h

theorem rep358 (A : Finset Point) (hA : IsPalette false A {1,3,19,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,19,21}) 729 9 (neighbors false {1,3,19,21}) = false := by decide
  exact of_search false {1,3,19,21} A hA h

theorem rep359 (A : Finset Point) (hA : IsPalette false A {1,3,19,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,19,23}) 729 9 (neighbors false {1,3,19,23}) = false := by decide
  exact of_search false {1,3,19,23} A hA h

theorem rep360 (A : Finset Point) (hA : IsPalette false A {1,3,19,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,19,24}) 729 9 (neighbors false {1,3,19,24}) = false := by decide
  exact of_search false {1,3,19,24} A hA h

theorem rep361 (A : Finset Point) (hA : IsPalette false A {1,3,19,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,19,25}) 729 9 (neighbors false {1,3,19,25}) = false := by decide
  exact of_search false {1,3,19,25} A hA h

theorem rep362 (A : Finset Point) (hA : IsPalette false A {1,3,19,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,19,26}) 729 9 (neighbors false {1,3,19,26}) = false := by decide
  exact of_search false {1,3,19,26} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep330
#print axioms W50.F27FourPalette.rep331
#print axioms W50.F27FourPalette.rep332
#print axioms W50.F27FourPalette.rep333
#print axioms W50.F27FourPalette.rep334
#print axioms W50.F27FourPalette.rep335
#print axioms W50.F27FourPalette.rep336
#print axioms W50.F27FourPalette.rep337
#print axioms W50.F27FourPalette.rep338
#print axioms W50.F27FourPalette.rep339
#print axioms W50.F27FourPalette.rep340
#print axioms W50.F27FourPalette.rep341
#print axioms W50.F27FourPalette.rep342
#print axioms W50.F27FourPalette.rep343
#print axioms W50.F27FourPalette.rep344
#print axioms W50.F27FourPalette.rep345
#print axioms W50.F27FourPalette.rep346
#print axioms W50.F27FourPalette.rep347
#print axioms W50.F27FourPalette.rep348
#print axioms W50.F27FourPalette.rep349
#print axioms W50.F27FourPalette.rep350
#print axioms W50.F27FourPalette.rep351
#print axioms W50.F27FourPalette.rep352
#print axioms W50.F27FourPalette.rep353
#print axioms W50.F27FourPalette.rep354
#print axioms W50.F27FourPalette.rep355
#print axioms W50.F27FourPalette.rep356
#print axioms W50.F27FourPalette.rep357
#print axioms W50.F27FourPalette.rep358
#print axioms W50.F27FourPalette.rep359
#print axioms W50.F27FourPalette.rep360
#print axioms W50.F27FourPalette.rep361
#print axioms W50.F27FourPalette.rep362
