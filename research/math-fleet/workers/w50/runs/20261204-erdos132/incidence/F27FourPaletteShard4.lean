import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep132 (A : Finset Point) (hA : IsPalette true A {1,3,13,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,13,24}) 729 9 (neighbors true {1,3,13,24}) = false := by decide
  exact of_search true {1,3,13,24} A hA h

theorem rep133 (A : Finset Point) (hA : IsPalette true A {1,3,13,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,13,25}) 729 9 (neighbors true {1,3,13,25}) = false := by decide
  exact of_search true {1,3,13,25} A hA h

theorem rep134 (A : Finset Point) (hA : IsPalette true A {1,3,14,15}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,14,15}) 729 9 (neighbors true {1,3,14,15}) = false := by decide
  exact of_search true {1,3,14,15} A hA h

theorem rep135 (A : Finset Point) (hA : IsPalette true A {1,3,14,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,14,16}) 729 9 (neighbors true {1,3,14,16}) = false := by decide
  exact of_search true {1,3,14,16} A hA h

theorem rep136 (A : Finset Point) (hA : IsPalette true A {1,3,14,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,14,18}) 729 9 (neighbors true {1,3,14,18}) = false := by decide
  exact of_search true {1,3,14,18} A hA h

theorem rep137 (A : Finset Point) (hA : IsPalette true A {1,3,14,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,14,19}) 729 9 (neighbors true {1,3,14,19}) = false := by decide
  exact of_search true {1,3,14,19} A hA h

theorem rep138 (A : Finset Point) (hA : IsPalette true A {1,3,14,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,14,20}) 729 9 (neighbors true {1,3,14,20}) = false := by decide
  exact of_search true {1,3,14,20} A hA h

theorem rep139 (A : Finset Point) (hA : IsPalette true A {1,3,14,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,14,21}) 729 9 (neighbors true {1,3,14,21}) = false := by decide
  exact of_search true {1,3,14,21} A hA h

theorem rep140 (A : Finset Point) (hA : IsPalette true A {1,3,14,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,14,26}) 729 9 (neighbors true {1,3,14,26}) = false := by decide
  exact of_search true {1,3,14,26} A hA h

theorem rep141 (A : Finset Point) (hA : IsPalette true A {1,3,15,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,15,20}) 729 9 (neighbors true {1,3,15,20}) = false := by decide
  exact of_search true {1,3,15,20} A hA h

theorem rep142 (A : Finset Point) (hA : IsPalette true A {1,3,16,17}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,16,17}) 729 9 (neighbors true {1,3,16,17}) = false := by decide
  exact of_search true {1,3,16,17} A hA h

theorem rep143 (A : Finset Point) (hA : IsPalette true A {1,3,16,18}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,16,18}) 729 9 (neighbors true {1,3,16,18}) = false := by decide
  exact of_search true {1,3,16,18} A hA h

theorem rep144 (A : Finset Point) (hA : IsPalette true A {1,3,16,19}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,16,19}) 729 9 (neighbors true {1,3,16,19}) = false := by decide
  exact of_search true {1,3,16,19} A hA h

theorem rep145 (A : Finset Point) (hA : IsPalette true A {1,3,16,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,16,20}) 729 9 (neighbors true {1,3,16,20}) = false := by decide
  exact of_search true {1,3,16,20} A hA h

theorem rep146 (A : Finset Point) (hA : IsPalette true A {1,3,16,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,16,21}) 729 9 (neighbors true {1,3,16,21}) = false := by decide
  exact of_search true {1,3,16,21} A hA h

theorem rep147 (A : Finset Point) (hA : IsPalette true A {1,3,16,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,16,24}) 729 9 (neighbors true {1,3,16,24}) = false := by decide
  exact of_search true {1,3,16,24} A hA h

theorem rep148 (A : Finset Point) (hA : IsPalette true A {1,3,16,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,16,25}) 729 9 (neighbors true {1,3,16,25}) = false := by decide
  exact of_search true {1,3,16,25} A hA h

theorem rep149 (A : Finset Point) (hA : IsPalette true A {1,3,16,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,16,26}) 729 9 (neighbors true {1,3,16,26}) = false := by decide
  exact of_search true {1,3,16,26} A hA h

theorem rep150 (A : Finset Point) (hA : IsPalette true A {1,3,17,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,17,20}) 729 9 (neighbors true {1,3,17,20}) = false := by decide
  exact of_search true {1,3,17,20} A hA h

theorem rep151 (A : Finset Point) (hA : IsPalette true A {1,3,17,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,17,23}) 729 9 (neighbors true {1,3,17,23}) = false := by decide
  exact of_search true {1,3,17,23} A hA h

theorem rep152 (A : Finset Point) (hA : IsPalette true A {1,3,17,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,17,24}) 729 9 (neighbors true {1,3,17,24}) = false := by decide
  exact of_search true {1,3,17,24} A hA h

theorem rep153 (A : Finset Point) (hA : IsPalette true A {1,3,17,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,17,25}) 729 9 (neighbors true {1,3,17,25}) = false := by decide
  exact of_search true {1,3,17,25} A hA h

theorem rep154 (A : Finset Point) (hA : IsPalette true A {1,3,17,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,17,26}) 729 9 (neighbors true {1,3,17,26}) = false := by decide
  exact of_search true {1,3,17,26} A hA h

theorem rep155 (A : Finset Point) (hA : IsPalette true A {1,3,18,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,18,20}) 729 9 (neighbors true {1,3,18,20}) = false := by decide
  exact of_search true {1,3,18,20} A hA h

theorem rep156 (A : Finset Point) (hA : IsPalette true A {1,3,18,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,18,21}) 729 9 (neighbors true {1,3,18,21}) = false := by decide
  exact of_search true {1,3,18,21} A hA h

theorem rep157 (A : Finset Point) (hA : IsPalette true A {1,3,18,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,18,24}) 729 9 (neighbors true {1,3,18,24}) = false := by decide
  exact of_search true {1,3,18,24} A hA h

theorem rep158 (A : Finset Point) (hA : IsPalette true A {1,3,18,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,18,25}) 729 9 (neighbors true {1,3,18,25}) = false := by decide
  exact of_search true {1,3,18,25} A hA h

theorem rep159 (A : Finset Point) (hA : IsPalette true A {1,3,19,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,19,20}) 729 9 (neighbors true {1,3,19,20}) = false := by decide
  exact of_search true {1,3,19,20} A hA h

theorem rep160 (A : Finset Point) (hA : IsPalette true A {1,3,19,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,19,21}) 729 9 (neighbors true {1,3,19,21}) = false := by decide
  exact of_search true {1,3,19,21} A hA h

theorem rep161 (A : Finset Point) (hA : IsPalette true A {1,3,19,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,19,23}) 729 9 (neighbors true {1,3,19,23}) = false := by decide
  exact of_search true {1,3,19,23} A hA h

theorem rep162 (A : Finset Point) (hA : IsPalette true A {1,3,19,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,19,24}) 729 9 (neighbors true {1,3,19,24}) = false := by decide
  exact of_search true {1,3,19,24} A hA h

theorem rep163 (A : Finset Point) (hA : IsPalette true A {1,3,19,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,19,25}) 729 9 (neighbors true {1,3,19,25}) = false := by decide
  exact of_search true {1,3,19,25} A hA h

theorem rep164 (A : Finset Point) (hA : IsPalette true A {1,3,19,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,19,26}) 729 9 (neighbors true {1,3,19,26}) = false := by decide
  exact of_search true {1,3,19,26} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep132
#print axioms W50.F27FourPalette.rep133
#print axioms W50.F27FourPalette.rep134
#print axioms W50.F27FourPalette.rep135
#print axioms W50.F27FourPalette.rep136
#print axioms W50.F27FourPalette.rep137
#print axioms W50.F27FourPalette.rep138
#print axioms W50.F27FourPalette.rep139
#print axioms W50.F27FourPalette.rep140
#print axioms W50.F27FourPalette.rep141
#print axioms W50.F27FourPalette.rep142
#print axioms W50.F27FourPalette.rep143
#print axioms W50.F27FourPalette.rep144
#print axioms W50.F27FourPalette.rep145
#print axioms W50.F27FourPalette.rep146
#print axioms W50.F27FourPalette.rep147
#print axioms W50.F27FourPalette.rep148
#print axioms W50.F27FourPalette.rep149
#print axioms W50.F27FourPalette.rep150
#print axioms W50.F27FourPalette.rep151
#print axioms W50.F27FourPalette.rep152
#print axioms W50.F27FourPalette.rep153
#print axioms W50.F27FourPalette.rep154
#print axioms W50.F27FourPalette.rep155
#print axioms W50.F27FourPalette.rep156
#print axioms W50.F27FourPalette.rep157
#print axioms W50.F27FourPalette.rep158
#print axioms W50.F27FourPalette.rep159
#print axioms W50.F27FourPalette.rep160
#print axioms W50.F27FourPalette.rep161
#print axioms W50.F27FourPalette.rep162
#print axioms W50.F27FourPalette.rep163
#print axioms W50.F27FourPalette.rep164
