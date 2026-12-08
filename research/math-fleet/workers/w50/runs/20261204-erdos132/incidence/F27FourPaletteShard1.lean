import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep33 (A : Finset Point) (hA : IsPalette true A {1,2,9,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,23}) 729 9 (neighbors true {1,2,9,23}) = false := by decide
  exact of_search true {1,2,9,23} A hA h

theorem rep34 (A : Finset Point) (hA : IsPalette true A {1,2,9,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,24}) 729 9 (neighbors true {1,2,9,24}) = false := by decide
  exact of_search true {1,2,9,24} A hA h

theorem rep35 (A : Finset Point) (hA : IsPalette true A {1,2,9,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,9,25}) 729 9 (neighbors true {1,2,9,25}) = false := by decide
  exact of_search true {1,2,9,25} A hA h

theorem rep36 (A : Finset Point) (hA : IsPalette true A {1,2,10,11}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,10,11}) 729 9 (neighbors true {1,2,10,11}) = false := by decide
  exact of_search true {1,2,10,11} A hA h

theorem rep37 (A : Finset Point) (hA : IsPalette true A {1,2,10,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,10,12}) 729 9 (neighbors true {1,2,10,12}) = false := by decide
  exact of_search true {1,2,10,12} A hA h

theorem rep38 (A : Finset Point) (hA : IsPalette true A {1,2,10,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,10,14}) 729 9 (neighbors true {1,2,10,14}) = false := by decide
  exact of_search true {1,2,10,14} A hA h

theorem rep39 (A : Finset Point) (hA : IsPalette true A {1,2,10,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,10,15}) 729 9 (neighbors true {1,2,10,15}) = false := by decide
  exact of_search true {1,2,10,15} A hA h

theorem rep40 (A : Finset Point) (hA : IsPalette true A {1,2,10,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,10,19}) 729 9 (neighbors true {1,2,10,19}) = false := by decide
  exact of_search true {1,2,10,19} A hA h

theorem rep41 (A : Finset Point) (hA : IsPalette true A {1,2,10,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,10,21}) 729 9 (neighbors true {1,2,10,21}) = false := by decide
  exact of_search true {1,2,10,21} A hA h

theorem rep42 (A : Finset Point) (hA : IsPalette true A {1,2,10,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,10,22}) 729 9 (neighbors true {1,2,10,22}) = false := by decide
  exact of_search true {1,2,10,22} A hA h

theorem rep43 (A : Finset Point) (hA : IsPalette true A {1,2,10,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,10,24}) 729 9 (neighbors true {1,2,10,24}) = false := by decide
  exact of_search true {1,2,10,24} A hA h

theorem rep44 (A : Finset Point) (hA : IsPalette true A {1,2,11,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,11,12}) 729 9 (neighbors true {1,2,11,12}) = false := by decide
  exact of_search true {1,2,11,12} A hA h

theorem rep45 (A : Finset Point) (hA : IsPalette true A {1,2,11,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,2,11,21}) 729 9 (neighbors true {1,2,11,21}) = false := by decide
  exact of_search true {1,2,11,21} A hA h

theorem rep46 (A : Finset Point) (hA : IsPalette true A {1,3,4,5}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,5}) 729 9 (neighbors true {1,3,4,5}) = false := by decide
  exact of_search true {1,3,4,5} A hA h

theorem rep47 (A : Finset Point) (hA : IsPalette true A {1,3,4,7}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,7}) 729 9 (neighbors true {1,3,4,7}) = false := by decide
  exact of_search true {1,3,4,7} A hA h

theorem rep48 (A : Finset Point) (hA : IsPalette true A {1,3,4,9}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,9}) 729 9 (neighbors true {1,3,4,9}) = false := by decide
  exact of_search true {1,3,4,9} A hA h

theorem rep49 (A : Finset Point) (hA : IsPalette true A {1,3,4,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,10}) 729 9 (neighbors true {1,3,4,10}) = false := by decide
  exact of_search true {1,3,4,10} A hA h

theorem rep50 (A : Finset Point) (hA : IsPalette true A {1,3,4,11}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,11}) 729 9 (neighbors true {1,3,4,11}) = false := by decide
  exact of_search true {1,3,4,11} A hA h

theorem rep51 (A : Finset Point) (hA : IsPalette true A {1,3,4,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,12}) 729 9 (neighbors true {1,3,4,12}) = false := by decide
  exact of_search true {1,3,4,12} A hA h

theorem rep52 (A : Finset Point) (hA : IsPalette true A {1,3,4,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,13}) 729 9 (neighbors true {1,3,4,13}) = false := by decide
  exact of_search true {1,3,4,13} A hA h

theorem rep53 (A : Finset Point) (hA : IsPalette true A {1,3,4,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,14}) 729 9 (neighbors true {1,3,4,14}) = false := by decide
  exact of_search true {1,3,4,14} A hA h

theorem rep54 (A : Finset Point) (hA : IsPalette true A {1,3,4,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,15}) 729 9 (neighbors true {1,3,4,15}) = false := by decide
  exact of_search true {1,3,4,15} A hA h

theorem rep55 (A : Finset Point) (hA : IsPalette true A {1,3,4,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,16}) 729 9 (neighbors true {1,3,4,16}) = false := by decide
  exact of_search true {1,3,4,16} A hA h

theorem rep56 (A : Finset Point) (hA : IsPalette true A {1,3,4,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,17}) 729 9 (neighbors true {1,3,4,17}) = false := by decide
  exact of_search true {1,3,4,17} A hA h

theorem rep57 (A : Finset Point) (hA : IsPalette true A {1,3,4,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,18}) 729 9 (neighbors true {1,3,4,18}) = false := by decide
  exact of_search true {1,3,4,18} A hA h

theorem rep58 (A : Finset Point) (hA : IsPalette true A {1,3,4,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,19}) 729 9 (neighbors true {1,3,4,19}) = false := by decide
  exact of_search true {1,3,4,19} A hA h

theorem rep59 (A : Finset Point) (hA : IsPalette true A {1,3,4,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,20}) 729 9 (neighbors true {1,3,4,20}) = false := by decide
  exact of_search true {1,3,4,20} A hA h

theorem rep60 (A : Finset Point) (hA : IsPalette true A {1,3,4,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,21}) 729 9 (neighbors true {1,3,4,21}) = false := by decide
  exact of_search true {1,3,4,21} A hA h

theorem rep61 (A : Finset Point) (hA : IsPalette true A {1,3,4,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,22}) 729 9 (neighbors true {1,3,4,22}) = false := by decide
  exact of_search true {1,3,4,22} A hA h

theorem rep62 (A : Finset Point) (hA : IsPalette true A {1,3,4,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,23}) 729 9 (neighbors true {1,3,4,23}) = false := by decide
  exact of_search true {1,3,4,23} A hA h

theorem rep63 (A : Finset Point) (hA : IsPalette true A {1,3,4,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,24}) 729 9 (neighbors true {1,3,4,24}) = false := by decide
  exact of_search true {1,3,4,24} A hA h

theorem rep64 (A : Finset Point) (hA : IsPalette true A {1,3,4,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,25}) 729 9 (neighbors true {1,3,4,25}) = false := by decide
  exact of_search true {1,3,4,25} A hA h

theorem rep65 (A : Finset Point) (hA : IsPalette true A {1,3,4,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,4,26}) 729 9 (neighbors true {1,3,4,26}) = false := by decide
  exact of_search true {1,3,4,26} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep33
#print axioms W50.F27FourPalette.rep34
#print axioms W50.F27FourPalette.rep35
#print axioms W50.F27FourPalette.rep36
#print axioms W50.F27FourPalette.rep37
#print axioms W50.F27FourPalette.rep38
#print axioms W50.F27FourPalette.rep39
#print axioms W50.F27FourPalette.rep40
#print axioms W50.F27FourPalette.rep41
#print axioms W50.F27FourPalette.rep42
#print axioms W50.F27FourPalette.rep43
#print axioms W50.F27FourPalette.rep44
#print axioms W50.F27FourPalette.rep45
#print axioms W50.F27FourPalette.rep46
#print axioms W50.F27FourPalette.rep47
#print axioms W50.F27FourPalette.rep48
#print axioms W50.F27FourPalette.rep49
#print axioms W50.F27FourPalette.rep50
#print axioms W50.F27FourPalette.rep51
#print axioms W50.F27FourPalette.rep52
#print axioms W50.F27FourPalette.rep53
#print axioms W50.F27FourPalette.rep54
#print axioms W50.F27FourPalette.rep55
#print axioms W50.F27FourPalette.rep56
#print axioms W50.F27FourPalette.rep57
#print axioms W50.F27FourPalette.rep58
#print axioms W50.F27FourPalette.rep59
#print axioms W50.F27FourPalette.rep60
#print axioms W50.F27FourPalette.rep61
#print axioms W50.F27FourPalette.rep62
#print axioms W50.F27FourPalette.rep63
#print axioms W50.F27FourPalette.rep64
#print axioms W50.F27FourPalette.rep65
