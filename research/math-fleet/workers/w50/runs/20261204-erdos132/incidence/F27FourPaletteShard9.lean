import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep297 (A : Finset Point) (hA : IsPalette false A {1,3,8,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,8,23}) 729 9 (neighbors false {1,3,8,23}) = false := by decide
  exact of_search false {1,3,8,23} A hA h

theorem rep298 (A : Finset Point) (hA : IsPalette false A {1,3,8,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,8,24}) 729 9 (neighbors false {1,3,8,24}) = false := by decide
  exact of_search false {1,3,8,24} A hA h

theorem rep299 (A : Finset Point) (hA : IsPalette false A {1,3,8,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,8,25}) 729 9 (neighbors false {1,3,8,25}) = false := by decide
  exact of_search false {1,3,8,25} A hA h

theorem rep300 (A : Finset Point) (hA : IsPalette false A {1,3,8,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,8,26}) 729 9 (neighbors false {1,3,8,26}) = false := by decide
  exact of_search false {1,3,8,26} A hA h

theorem rep301 (A : Finset Point) (hA : IsPalette false A {1,3,9,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,10}) 729 9 (neighbors false {1,3,9,10}) = false := by decide
  exact of_search false {1,3,9,10} A hA h

theorem rep302 (A : Finset Point) (hA : IsPalette false A {1,3,9,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,13}) 729 9 (neighbors false {1,3,9,13}) = false := by decide
  exact of_search false {1,3,9,13} A hA h

theorem rep303 (A : Finset Point) (hA : IsPalette false A {1,3,9,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,14}) 729 9 (neighbors false {1,3,9,14}) = false := by decide
  exact of_search false {1,3,9,14} A hA h

theorem rep304 (A : Finset Point) (hA : IsPalette false A {1,3,9,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,16}) 729 9 (neighbors false {1,3,9,16}) = false := by decide
  exact of_search false {1,3,9,16} A hA h

theorem rep305 (A : Finset Point) (hA : IsPalette false A {1,3,9,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,17}) 729 9 (neighbors false {1,3,9,17}) = false := by decide
  exact of_search false {1,3,9,17} A hA h

theorem rep306 (A : Finset Point) (hA : IsPalette false A {1,3,9,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,19}) 729 9 (neighbors false {1,3,9,19}) = false := by decide
  exact of_search false {1,3,9,19} A hA h

theorem rep307 (A : Finset Point) (hA : IsPalette false A {1,3,9,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,20}) 729 9 (neighbors false {1,3,9,20}) = false := by decide
  exact of_search false {1,3,9,20} A hA h

theorem rep308 (A : Finset Point) (hA : IsPalette false A {1,3,9,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,22}) 729 9 (neighbors false {1,3,9,22}) = false := by decide
  exact of_search false {1,3,9,22} A hA h

theorem rep309 (A : Finset Point) (hA : IsPalette false A {1,3,9,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,23}) 729 9 (neighbors false {1,3,9,23}) = false := by decide
  exact of_search false {1,3,9,23} A hA h

theorem rep310 (A : Finset Point) (hA : IsPalette false A {1,3,9,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,25}) 729 9 (neighbors false {1,3,9,25}) = false := by decide
  exact of_search false {1,3,9,25} A hA h

theorem rep311 (A : Finset Point) (hA : IsPalette false A {1,3,9,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,9,26}) 729 9 (neighbors false {1,3,9,26}) = false := by decide
  exact of_search false {1,3,9,26} A hA h

theorem rep312 (A : Finset Point) (hA : IsPalette false A {1,3,10,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,12}) 729 9 (neighbors false {1,3,10,12}) = false := by decide
  exact of_search false {1,3,10,12} A hA h

theorem rep313 (A : Finset Point) (hA : IsPalette false A {1,3,10,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,14}) 729 9 (neighbors false {1,3,10,14}) = false := by decide
  exact of_search false {1,3,10,14} A hA h

theorem rep314 (A : Finset Point) (hA : IsPalette false A {1,3,10,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,15}) 729 9 (neighbors false {1,3,10,15}) = false := by decide
  exact of_search false {1,3,10,15} A hA h

theorem rep315 (A : Finset Point) (hA : IsPalette false A {1,3,10,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,16}) 729 9 (neighbors false {1,3,10,16}) = false := by decide
  exact of_search false {1,3,10,16} A hA h

theorem rep316 (A : Finset Point) (hA : IsPalette false A {1,3,10,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,17}) 729 9 (neighbors false {1,3,10,17}) = false := by decide
  exact of_search false {1,3,10,17} A hA h

theorem rep317 (A : Finset Point) (hA : IsPalette false A {1,3,10,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,18}) 729 9 (neighbors false {1,3,10,18}) = false := by decide
  exact of_search false {1,3,10,18} A hA h

theorem rep318 (A : Finset Point) (hA : IsPalette false A {1,3,10,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,21}) 729 9 (neighbors false {1,3,10,21}) = false := by decide
  exact of_search false {1,3,10,21} A hA h

theorem rep319 (A : Finset Point) (hA : IsPalette false A {1,3,10,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,22}) 729 9 (neighbors false {1,3,10,22}) = false := by decide
  exact of_search false {1,3,10,22} A hA h

theorem rep320 (A : Finset Point) (hA : IsPalette false A {1,3,10,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,23}) 729 9 (neighbors false {1,3,10,23}) = false := by decide
  exact of_search false {1,3,10,23} A hA h

theorem rep321 (A : Finset Point) (hA : IsPalette false A {1,3,10,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,24}) 729 9 (neighbors false {1,3,10,24}) = false := by decide
  exact of_search false {1,3,10,24} A hA h

theorem rep322 (A : Finset Point) (hA : IsPalette false A {1,3,10,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,10,25}) 729 9 (neighbors false {1,3,10,25}) = false := by decide
  exact of_search false {1,3,10,25} A hA h

theorem rep323 (A : Finset Point) (hA : IsPalette false A {1,3,12,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,12,16}) 729 9 (neighbors false {1,3,12,16}) = false := by decide
  exact of_search false {1,3,12,16} A hA h

theorem rep324 (A : Finset Point) (hA : IsPalette false A {1,3,12,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,12,23}) 729 9 (neighbors false {1,3,12,23}) = false := by decide
  exact of_search false {1,3,12,23} A hA h

theorem rep325 (A : Finset Point) (hA : IsPalette false A {1,3,13,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,13,14}) 729 9 (neighbors false {1,3,13,14}) = false := by decide
  exact of_search false {1,3,13,14} A hA h

theorem rep326 (A : Finset Point) (hA : IsPalette false A {1,3,13,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,13,17}) 729 9 (neighbors false {1,3,13,17}) = false := by decide
  exact of_search false {1,3,13,17} A hA h

theorem rep327 (A : Finset Point) (hA : IsPalette false A {1,3,13,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,13,18}) 729 9 (neighbors false {1,3,13,18}) = false := by decide
  exact of_search false {1,3,13,18} A hA h

theorem rep328 (A : Finset Point) (hA : IsPalette false A {1,3,13,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,13,21}) 729 9 (neighbors false {1,3,13,21}) = false := by decide
  exact of_search false {1,3,13,21} A hA h

theorem rep329 (A : Finset Point) (hA : IsPalette false A {1,3,13,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,13,22}) 729 9 (neighbors false {1,3,13,22}) = false := by decide
  exact of_search false {1,3,13,22} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep297
#print axioms W50.F27FourPalette.rep298
#print axioms W50.F27FourPalette.rep299
#print axioms W50.F27FourPalette.rep300
#print axioms W50.F27FourPalette.rep301
#print axioms W50.F27FourPalette.rep302
#print axioms W50.F27FourPalette.rep303
#print axioms W50.F27FourPalette.rep304
#print axioms W50.F27FourPalette.rep305
#print axioms W50.F27FourPalette.rep306
#print axioms W50.F27FourPalette.rep307
#print axioms W50.F27FourPalette.rep308
#print axioms W50.F27FourPalette.rep309
#print axioms W50.F27FourPalette.rep310
#print axioms W50.F27FourPalette.rep311
#print axioms W50.F27FourPalette.rep312
#print axioms W50.F27FourPalette.rep313
#print axioms W50.F27FourPalette.rep314
#print axioms W50.F27FourPalette.rep315
#print axioms W50.F27FourPalette.rep316
#print axioms W50.F27FourPalette.rep317
#print axioms W50.F27FourPalette.rep318
#print axioms W50.F27FourPalette.rep319
#print axioms W50.F27FourPalette.rep320
#print axioms W50.F27FourPalette.rep321
#print axioms W50.F27FourPalette.rep322
#print axioms W50.F27FourPalette.rep323
#print axioms W50.F27FourPalette.rep324
#print axioms W50.F27FourPalette.rep325
#print axioms W50.F27FourPalette.rep326
#print axioms W50.F27FourPalette.rep327
#print axioms W50.F27FourPalette.rep328
#print axioms W50.F27FourPalette.rep329
