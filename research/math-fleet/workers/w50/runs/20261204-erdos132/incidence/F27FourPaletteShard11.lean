import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep363 (A : Finset Point) (hA : IsPalette false A {1,3,20,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,20,21}) 729 9 (neighbors false {1,3,20,21}) = false := by decide
  exact of_search false {1,3,20,21} A hA h

theorem rep364 (A : Finset Point) (hA : IsPalette false A {1,3,20,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,20,23}) 729 9 (neighbors false {1,3,20,23}) = false := by decide
  exact of_search false {1,3,20,23} A hA h

theorem rep365 (A : Finset Point) (hA : IsPalette false A {1,3,20,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,20,24}) 729 9 (neighbors false {1,3,20,24}) = false := by decide
  exact of_search false {1,3,20,24} A hA h

theorem rep366 (A : Finset Point) (hA : IsPalette false A {1,3,20,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,20,26}) 729 9 (neighbors false {1,3,20,26}) = false := by decide
  exact of_search false {1,3,20,26} A hA h

theorem rep367 (A : Finset Point) (hA : IsPalette false A {1,3,21,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,21,24}) 729 9 (neighbors false {1,3,21,24}) = false := by decide
  exact of_search false {1,3,21,24} A hA h

theorem rep368 (A : Finset Point) (hA : IsPalette false A {1,3,21,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,21,25}) 729 9 (neighbors false {1,3,21,25}) = false := by decide
  exact of_search false {1,3,21,25} A hA h

theorem rep369 (A : Finset Point) (hA : IsPalette false A {1,3,21,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,21,26}) 729 9 (neighbors false {1,3,21,26}) = false := by decide
  exact of_search false {1,3,21,26} A hA h

theorem rep370 (A : Finset Point) (hA : IsPalette false A {1,3,23,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,23,24}) 729 9 (neighbors false {1,3,23,24}) = false := by decide
  exact of_search false {1,3,23,24} A hA h

theorem rep371 (A : Finset Point) (hA : IsPalette false A {1,3,23,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,23,25}) 729 9 (neighbors false {1,3,23,25}) = false := by decide
  exact of_search false {1,3,23,25} A hA h

theorem rep372 (A : Finset Point) (hA : IsPalette false A {1,3,24,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,24,25}) 729 9 (neighbors false {1,3,24,25}) = false := by decide
  exact of_search false {1,3,24,25} A hA h

theorem rep373 (A : Finset Point) (hA : IsPalette false A {1,3,25,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,3,25,26}) 729 9 (neighbors false {1,3,25,26}) = false := by decide
  exact of_search false {1,3,25,26} A hA h

theorem rep374 (A : Finset Point) (hA : IsPalette false A {1,6,7,8}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,7,8}) 729 9 (neighbors false {1,6,7,8}) = false := by decide
  exact of_search false {1,6,7,8} A hA h

theorem rep375 (A : Finset Point) (hA : IsPalette false A {1,6,7,9}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,7,9}) 729 9 (neighbors false {1,6,7,9}) = false := by decide
  exact of_search false {1,6,7,9} A hA h

theorem rep376 (A : Finset Point) (hA : IsPalette false A {1,6,7,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,7,13}) 729 9 (neighbors false {1,6,7,13}) = false := by decide
  exact of_search false {1,6,7,13} A hA h

theorem rep377 (A : Finset Point) (hA : IsPalette false A {1,6,7,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,7,14}) 729 9 (neighbors false {1,6,7,14}) = false := by decide
  exact of_search false {1,6,7,14} A hA h

theorem rep378 (A : Finset Point) (hA : IsPalette false A {1,6,7,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,7,16}) 729 9 (neighbors false {1,6,7,16}) = false := by decide
  exact of_search false {1,6,7,16} A hA h

theorem rep379 (A : Finset Point) (hA : IsPalette false A {1,6,7,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,7,20}) 729 9 (neighbors false {1,6,7,20}) = false := by decide
  exact of_search false {1,6,7,20} A hA h

theorem rep380 (A : Finset Point) (hA : IsPalette false A {1,6,7,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,7,22}) 729 9 (neighbors false {1,6,7,22}) = false := by decide
  exact of_search false {1,6,7,22} A hA h

theorem rep381 (A : Finset Point) (hA : IsPalette false A {1,6,7,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,7,25}) 729 9 (neighbors false {1,6,7,25}) = false := by decide
  exact of_search false {1,6,7,25} A hA h

theorem rep382 (A : Finset Point) (hA : IsPalette false A {1,6,9,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,9,10}) 729 9 (neighbors false {1,6,9,10}) = false := by decide
  exact of_search false {1,6,9,10} A hA h

theorem rep383 (A : Finset Point) (hA : IsPalette false A {1,6,9,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,9,14}) 729 9 (neighbors false {1,6,9,14}) = false := by decide
  exact of_search false {1,6,9,14} A hA h

theorem rep384 (A : Finset Point) (hA : IsPalette false A {1,6,9,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,9,20}) 729 9 (neighbors false {1,6,9,20}) = false := by decide
  exact of_search false {1,6,9,20} A hA h

theorem rep385 (A : Finset Point) (hA : IsPalette false A {1,6,9,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,9,23}) 729 9 (neighbors false {1,6,9,23}) = false := by decide
  exact of_search false {1,6,9,23} A hA h

theorem rep386 (A : Finset Point) (hA : IsPalette false A {1,6,9,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,9,25}) 729 9 (neighbors false {1,6,9,25}) = false := by decide
  exact of_search false {1,6,9,25} A hA h

theorem rep387 (A : Finset Point) (hA : IsPalette false A {1,6,10,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,10,16}) 729 9 (neighbors false {1,6,10,16}) = false := by decide
  exact of_search false {1,6,10,16} A hA h

theorem rep388 (A : Finset Point) (hA : IsPalette false A {1,6,10,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,10,23}) 729 9 (neighbors false {1,6,10,23}) = false := by decide
  exact of_search false {1,6,10,23} A hA h

theorem rep389 (A : Finset Point) (hA : IsPalette false A {1,6,10,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,10,25}) 729 9 (neighbors false {1,6,10,25}) = false := by decide
  exact of_search false {1,6,10,25} A hA h

theorem rep390 (A : Finset Point) (hA : IsPalette false A {1,6,13,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,13,14}) 729 9 (neighbors false {1,6,13,14}) = false := by decide
  exact of_search false {1,6,13,14} A hA h

theorem rep391 (A : Finset Point) (hA : IsPalette false A {1,6,13,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,13,22}) 729 9 (neighbors false {1,6,13,22}) = false := by decide
  exact of_search false {1,6,13,22} A hA h

theorem rep392 (A : Finset Point) (hA : IsPalette false A {1,6,13,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,13,25}) 729 9 (neighbors false {1,6,13,25}) = false := by decide
  exact of_search false {1,6,13,25} A hA h

theorem rep393 (A : Finset Point) (hA : IsPalette false A {1,6,14,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,14,20}) 729 9 (neighbors false {1,6,14,20}) = false := by decide
  exact of_search false {1,6,14,20} A hA h

theorem rep394 (A : Finset Point) (hA : IsPalette false A {1,6,16,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,16,20}) 729 9 (neighbors false {1,6,16,20}) = false := by decide
  exact of_search false {1,6,16,20} A hA h

theorem rep395 (A : Finset Point) (hA : IsPalette false A {1,6,20,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent false {1,6,20,23}) 729 9 (neighbors false {1,6,20,23}) = false := by decide
  exact of_search false {1,6,20,23} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep363
#print axioms W50.F27FourPalette.rep364
#print axioms W50.F27FourPalette.rep365
#print axioms W50.F27FourPalette.rep366
#print axioms W50.F27FourPalette.rep367
#print axioms W50.F27FourPalette.rep368
#print axioms W50.F27FourPalette.rep369
#print axioms W50.F27FourPalette.rep370
#print axioms W50.F27FourPalette.rep371
#print axioms W50.F27FourPalette.rep372
#print axioms W50.F27FourPalette.rep373
#print axioms W50.F27FourPalette.rep374
#print axioms W50.F27FourPalette.rep375
#print axioms W50.F27FourPalette.rep376
#print axioms W50.F27FourPalette.rep377
#print axioms W50.F27FourPalette.rep378
#print axioms W50.F27FourPalette.rep379
#print axioms W50.F27FourPalette.rep380
#print axioms W50.F27FourPalette.rep381
#print axioms W50.F27FourPalette.rep382
#print axioms W50.F27FourPalette.rep383
#print axioms W50.F27FourPalette.rep384
#print axioms W50.F27FourPalette.rep385
#print axioms W50.F27FourPalette.rep386
#print axioms W50.F27FourPalette.rep387
#print axioms W50.F27FourPalette.rep388
#print axioms W50.F27FourPalette.rep389
#print axioms W50.F27FourPalette.rep390
#print axioms W50.F27FourPalette.rep391
#print axioms W50.F27FourPalette.rep392
#print axioms W50.F27FourPalette.rep393
#print axioms W50.F27FourPalette.rep394
#print axioms W50.F27FourPalette.rep395
