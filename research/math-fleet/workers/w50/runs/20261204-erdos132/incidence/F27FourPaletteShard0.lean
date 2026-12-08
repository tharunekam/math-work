import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep0 (A : Finset Point) (hA : IsPalette true A {1,2,3,4}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,4}) 729 9 (neighbors true {1,2,3,4}) = false := by decide
  exact of_search true {1,2,3,4} A hA h

theorem rep1 (A : Finset Point) (hA : IsPalette true A {1,2,3,6}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,6}) 729 9 (neighbors true {1,2,3,6}) = false := by decide
  exact of_search true {1,2,3,6} A hA h

theorem rep2 (A : Finset Point) (hA : IsPalette true A {1,2,3,7}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,7}) 729 9 (neighbors true {1,2,3,7}) = false := by decide
  exact of_search true {1,2,3,7} A hA h

theorem rep3 (A : Finset Point) (hA : IsPalette true A {1,2,3,9}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,9}) 729 9 (neighbors true {1,2,3,9}) = false := by decide
  exact of_search true {1,2,3,9} A hA h

theorem rep4 (A : Finset Point) (hA : IsPalette true A {1,2,3,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,10}) 729 9 (neighbors true {1,2,3,10}) = false := by decide
  exact of_search true {1,2,3,10} A hA h

theorem rep5 (A : Finset Point) (hA : IsPalette true A {1,2,3,11}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,11}) 729 9 (neighbors true {1,2,3,11}) = false := by decide
  exact of_search true {1,2,3,11} A hA h

theorem rep6 (A : Finset Point) (hA : IsPalette true A {1,2,3,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,12}) 729 9 (neighbors true {1,2,3,12}) = false := by decide
  exact of_search true {1,2,3,12} A hA h

theorem rep7 (A : Finset Point) (hA : IsPalette true A {1,2,3,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,13}) 729 9 (neighbors true {1,2,3,13}) = false := by decide
  exact of_search true {1,2,3,13} A hA h

theorem rep8 (A : Finset Point) (hA : IsPalette true A {1,2,3,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,14}) 729 9 (neighbors true {1,2,3,14}) = false := by decide
  exact of_search true {1,2,3,14} A hA h

theorem rep9 (A : Finset Point) (hA : IsPalette true A {1,2,3,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,15}) 729 9 (neighbors true {1,2,3,15}) = false := by decide
  exact of_search true {1,2,3,15} A hA h

theorem rep10 (A : Finset Point) (hA : IsPalette true A {1,2,3,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,16}) 729 9 (neighbors true {1,2,3,16}) = false := by decide
  exact of_search true {1,2,3,16} A hA h

theorem rep11 (A : Finset Point) (hA : IsPalette true A {1,2,3,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,17}) 729 9 (neighbors true {1,2,3,17}) = false := by decide
  exact of_search true {1,2,3,17} A hA h

theorem rep12 (A : Finset Point) (hA : IsPalette true A {1,2,3,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,18}) 729 9 (neighbors true {1,2,3,18}) = false := by decide
  exact of_search true {1,2,3,18} A hA h

theorem rep13 (A : Finset Point) (hA : IsPalette true A {1,2,3,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,19}) 729 9 (neighbors true {1,2,3,19}) = false := by decide
  exact of_search true {1,2,3,19} A hA h

theorem rep14 (A : Finset Point) (hA : IsPalette true A {1,2,3,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,20}) 729 9 (neighbors true {1,2,3,20}) = false := by decide
  exact of_search true {1,2,3,20} A hA h

theorem rep15 (A : Finset Point) (hA : IsPalette true A {1,2,3,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,21}) 729 9 (neighbors true {1,2,3,21}) = false := by decide
  exact of_search true {1,2,3,21} A hA h

theorem rep16 (A : Finset Point) (hA : IsPalette true A {1,2,3,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,22}) 729 9 (neighbors true {1,2,3,22}) = false := by decide
  exact of_search true {1,2,3,22} A hA h

theorem rep17 (A : Finset Point) (hA : IsPalette true A {1,2,3,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,23}) 729 9 (neighbors true {1,2,3,23}) = false := by decide
  exact of_search true {1,2,3,23} A hA h

theorem rep18 (A : Finset Point) (hA : IsPalette true A {1,2,3,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,24}) 729 9 (neighbors true {1,2,3,24}) = false := by decide
  exact of_search true {1,2,3,24} A hA h

theorem rep19 (A : Finset Point) (hA : IsPalette true A {1,2,3,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,25}) 729 9 (neighbors true {1,2,3,25}) = false := by decide
  exact of_search true {1,2,3,25} A hA h

theorem rep20 (A : Finset Point) (hA : IsPalette true A {1,2,3,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,3,26}) 729 9 (neighbors true {1,2,3,26}) = false := by decide
  exact of_search true {1,2,3,26} A hA h

theorem rep21 (A : Finset Point) (hA : IsPalette true A {1,2,9,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,10}) 729 9 (neighbors true {1,2,9,10}) = false := by decide
  exact of_search true {1,2,9,10} A hA h

theorem rep22 (A : Finset Point) (hA : IsPalette true A {1,2,9,11}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,11}) 729 9 (neighbors true {1,2,9,11}) = false := by decide
  exact of_search true {1,2,9,11} A hA h

theorem rep23 (A : Finset Point) (hA : IsPalette true A {1,2,9,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,12}) 729 9 (neighbors true {1,2,9,12}) = false := by decide
  exact of_search true {1,2,9,12} A hA h

theorem rep24 (A : Finset Point) (hA : IsPalette true A {1,2,9,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,13}) 729 9 (neighbors true {1,2,9,13}) = false := by decide
  exact of_search true {1,2,9,13} A hA h

theorem rep25 (A : Finset Point) (hA : IsPalette true A {1,2,9,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,14}) 729 9 (neighbors true {1,2,9,14}) = false := by decide
  exact of_search true {1,2,9,14} A hA h

theorem rep26 (A : Finset Point) (hA : IsPalette true A {1,2,9,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,15}) 729 9 (neighbors true {1,2,9,15}) = false := by decide
  exact of_search true {1,2,9,15} A hA h

theorem rep27 (A : Finset Point) (hA : IsPalette true A {1,2,9,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,17}) 729 9 (neighbors true {1,2,9,17}) = false := by decide
  exact of_search true {1,2,9,17} A hA h

theorem rep28 (A : Finset Point) (hA : IsPalette true A {1,2,9,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,18}) 729 9 (neighbors true {1,2,9,18}) = false := by decide
  exact of_search true {1,2,9,18} A hA h

theorem rep29 (A : Finset Point) (hA : IsPalette true A {1,2,9,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,19}) 729 9 (neighbors true {1,2,9,19}) = false := by decide
  exact of_search true {1,2,9,19} A hA h

theorem rep30 (A : Finset Point) (hA : IsPalette true A {1,2,9,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,20}) 729 9 (neighbors true {1,2,9,20}) = false := by decide
  exact of_search true {1,2,9,20} A hA h

theorem rep31 (A : Finset Point) (hA : IsPalette true A {1,2,9,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,21}) 729 9 (neighbors true {1,2,9,21}) = false := by decide
  exact of_search true {1,2,9,21} A hA h

theorem rep32 (A : Finset Point) (hA : IsPalette true A {1,2,9,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,22}) 729 9 (neighbors true {1,2,9,22}) = false := by decide
  exact of_search true {1,2,9,22} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep0
#print axioms W50.F27FourPalette.rep1
#print axioms W50.F27FourPalette.rep2
#print axioms W50.F27FourPalette.rep3
#print axioms W50.F27FourPalette.rep4
#print axioms W50.F27FourPalette.rep5
#print axioms W50.F27FourPalette.rep6
#print axioms W50.F27FourPalette.rep7
#print axioms W50.F27FourPalette.rep8
#print axioms W50.F27FourPalette.rep9
#print axioms W50.F27FourPalette.rep10
#print axioms W50.F27FourPalette.rep11
#print axioms W50.F27FourPalette.rep12
#print axioms W50.F27FourPalette.rep13
#print axioms W50.F27FourPalette.rep14
#print axioms W50.F27FourPalette.rep15
#print axioms W50.F27FourPalette.rep16
#print axioms W50.F27FourPalette.rep17
#print axioms W50.F27FourPalette.rep18
#print axioms W50.F27FourPalette.rep19
#print axioms W50.F27FourPalette.rep20
#print axioms W50.F27FourPalette.rep21
#print axioms W50.F27FourPalette.rep22
#print axioms W50.F27FourPalette.rep23
#print axioms W50.F27FourPalette.rep24
#print axioms W50.F27FourPalette.rep25
#print axioms W50.F27FourPalette.rep26
#print axioms W50.F27FourPalette.rep27
#print axioms W50.F27FourPalette.rep28
#print axioms W50.F27FourPalette.rep29
#print axioms W50.F27FourPalette.rep30
#print axioms W50.F27FourPalette.rep31
#print axioms W50.F27FourPalette.rep32
