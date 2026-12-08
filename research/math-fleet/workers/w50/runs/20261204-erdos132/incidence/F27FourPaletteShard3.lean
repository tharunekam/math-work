import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep99 (A : Finset Point) (hA : IsPalette true A {1,3,8,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,8,23}) 729 9 (neighbors true {1,3,8,23}) = false := by decide
  exact of_search true {1,3,8,23} A hA h

theorem rep100 (A : Finset Point) (hA : IsPalette true A {1,3,8,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,8,24}) 729 9 (neighbors true {1,3,8,24}) = false := by decide
  exact of_search true {1,3,8,24} A hA h

theorem rep101 (A : Finset Point) (hA : IsPalette true A {1,3,8,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,8,25}) 729 9 (neighbors true {1,3,8,25}) = false := by decide
  exact of_search true {1,3,8,25} A hA h

theorem rep102 (A : Finset Point) (hA : IsPalette true A {1,3,8,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,8,26}) 729 9 (neighbors true {1,3,8,26}) = false := by decide
  exact of_search true {1,3,8,26} A hA h

theorem rep103 (A : Finset Point) (hA : IsPalette true A {1,3,9,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,10}) 729 9 (neighbors true {1,3,9,10}) = false := by decide
  exact of_search true {1,3,9,10} A hA h

theorem rep104 (A : Finset Point) (hA : IsPalette true A {1,3,9,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,13}) 729 9 (neighbors true {1,3,9,13}) = false := by decide
  exact of_search true {1,3,9,13} A hA h

theorem rep105 (A : Finset Point) (hA : IsPalette true A {1,3,9,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,14}) 729 9 (neighbors true {1,3,9,14}) = false := by decide
  exact of_search true {1,3,9,14} A hA h

theorem rep106 (A : Finset Point) (hA : IsPalette true A {1,3,9,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,16}) 729 9 (neighbors true {1,3,9,16}) = false := by decide
  exact of_search true {1,3,9,16} A hA h

theorem rep107 (A : Finset Point) (hA : IsPalette true A {1,3,9,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,17}) 729 9 (neighbors true {1,3,9,17}) = false := by decide
  exact of_search true {1,3,9,17} A hA h

theorem rep108 (A : Finset Point) (hA : IsPalette true A {1,3,9,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,19}) 729 9 (neighbors true {1,3,9,19}) = false := by decide
  exact of_search true {1,3,9,19} A hA h

theorem rep109 (A : Finset Point) (hA : IsPalette true A {1,3,9,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,20}) 729 9 (neighbors true {1,3,9,20}) = false := by decide
  exact of_search true {1,3,9,20} A hA h

theorem rep110 (A : Finset Point) (hA : IsPalette true A {1,3,9,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,22}) 729 9 (neighbors true {1,3,9,22}) = false := by decide
  exact of_search true {1,3,9,22} A hA h

theorem rep111 (A : Finset Point) (hA : IsPalette true A {1,3,9,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,23}) 729 9 (neighbors true {1,3,9,23}) = false := by decide
  exact of_search true {1,3,9,23} A hA h

theorem rep112 (A : Finset Point) (hA : IsPalette true A {1,3,9,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,25}) 729 9 (neighbors true {1,3,9,25}) = false := by decide
  exact of_search true {1,3,9,25} A hA h

theorem rep113 (A : Finset Point) (hA : IsPalette true A {1,3,9,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,9,26}) 729 9 (neighbors true {1,3,9,26}) = false := by decide
  exact of_search true {1,3,9,26} A hA h

theorem rep114 (A : Finset Point) (hA : IsPalette true A {1,3,10,12}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,12}) 729 9 (neighbors true {1,3,10,12}) = false := by decide
  exact of_search true {1,3,10,12} A hA h

theorem rep115 (A : Finset Point) (hA : IsPalette true A {1,3,10,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,14}) 729 9 (neighbors true {1,3,10,14}) = false := by decide
  exact of_search true {1,3,10,14} A hA h

theorem rep116 (A : Finset Point) (hA : IsPalette true A {1,3,10,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,15}) 729 9 (neighbors true {1,3,10,15}) = false := by decide
  exact of_search true {1,3,10,15} A hA h

theorem rep117 (A : Finset Point) (hA : IsPalette true A {1,3,10,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,16}) 729 9 (neighbors true {1,3,10,16}) = false := by decide
  exact of_search true {1,3,10,16} A hA h

theorem rep118 (A : Finset Point) (hA : IsPalette true A {1,3,10,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,17}) 729 9 (neighbors true {1,3,10,17}) = false := by decide
  exact of_search true {1,3,10,17} A hA h

theorem rep119 (A : Finset Point) (hA : IsPalette true A {1,3,10,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,18}) 729 9 (neighbors true {1,3,10,18}) = false := by decide
  exact of_search true {1,3,10,18} A hA h

theorem rep120 (A : Finset Point) (hA : IsPalette true A {1,3,10,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,21}) 729 9 (neighbors true {1,3,10,21}) = false := by decide
  exact of_search true {1,3,10,21} A hA h

theorem rep121 (A : Finset Point) (hA : IsPalette true A {1,3,10,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,22}) 729 9 (neighbors true {1,3,10,22}) = false := by decide
  exact of_search true {1,3,10,22} A hA h

theorem rep122 (A : Finset Point) (hA : IsPalette true A {1,3,10,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,23}) 729 9 (neighbors true {1,3,10,23}) = false := by decide
  exact of_search true {1,3,10,23} A hA h

theorem rep123 (A : Finset Point) (hA : IsPalette true A {1,3,10,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,24}) 729 9 (neighbors true {1,3,10,24}) = false := by decide
  exact of_search true {1,3,10,24} A hA h

theorem rep124 (A : Finset Point) (hA : IsPalette true A {1,3,10,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,10,25}) 729 9 (neighbors true {1,3,10,25}) = false := by decide
  exact of_search true {1,3,10,25} A hA h

theorem rep125 (A : Finset Point) (hA : IsPalette true A {1,3,12,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,12,16}) 729 9 (neighbors true {1,3,12,16}) = false := by decide
  exact of_search true {1,3,12,16} A hA h

theorem rep126 (A : Finset Point) (hA : IsPalette true A {1,3,12,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,12,23}) 729 9 (neighbors true {1,3,12,23}) = false := by decide
  exact of_search true {1,3,12,23} A hA h

theorem rep127 (A : Finset Point) (hA : IsPalette true A {1,3,13,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,13,14}) 729 9 (neighbors true {1,3,13,14}) = false := by decide
  exact of_search true {1,3,13,14} A hA h

theorem rep128 (A : Finset Point) (hA : IsPalette true A {1,3,13,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,13,17}) 729 9 (neighbors true {1,3,13,17}) = false := by decide
  exact of_search true {1,3,13,17} A hA h

theorem rep129 (A : Finset Point) (hA : IsPalette true A {1,3,13,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,13,18}) 729 9 (neighbors true {1,3,13,18}) = false := by decide
  exact of_search true {1,3,13,18} A hA h

theorem rep130 (A : Finset Point) (hA : IsPalette true A {1,3,13,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,13,21}) 729 9 (neighbors true {1,3,13,21}) = false := by decide
  exact of_search true {1,3,13,21} A hA h

theorem rep131 (A : Finset Point) (hA : IsPalette true A {1,3,13,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,13,22}) 729 9 (neighbors true {1,3,13,22}) = false := by decide
  exact of_search true {1,3,13,22} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep99
#print axioms W50.F27FourPalette.rep100
#print axioms W50.F27FourPalette.rep101
#print axioms W50.F27FourPalette.rep102
#print axioms W50.F27FourPalette.rep103
#print axioms W50.F27FourPalette.rep104
#print axioms W50.F27FourPalette.rep105
#print axioms W50.F27FourPalette.rep106
#print axioms W50.F27FourPalette.rep107
#print axioms W50.F27FourPalette.rep108
#print axioms W50.F27FourPalette.rep109
#print axioms W50.F27FourPalette.rep110
#print axioms W50.F27FourPalette.rep111
#print axioms W50.F27FourPalette.rep112
#print axioms W50.F27FourPalette.rep113
#print axioms W50.F27FourPalette.rep114
#print axioms W50.F27FourPalette.rep115
#print axioms W50.F27FourPalette.rep116
#print axioms W50.F27FourPalette.rep117
#print axioms W50.F27FourPalette.rep118
#print axioms W50.F27FourPalette.rep119
#print axioms W50.F27FourPalette.rep120
#print axioms W50.F27FourPalette.rep121
#print axioms W50.F27FourPalette.rep122
#print axioms W50.F27FourPalette.rep123
#print axioms W50.F27FourPalette.rep124
#print axioms W50.F27FourPalette.rep125
#print axioms W50.F27FourPalette.rep126
#print axioms W50.F27FourPalette.rep127
#print axioms W50.F27FourPalette.rep128
#print axioms W50.F27FourPalette.rep129
#print axioms W50.F27FourPalette.rep130
#print axioms W50.F27FourPalette.rep131
