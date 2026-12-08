import F27FourPaletteCore

namespace W50.F27FourPalette
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem rep165 (A : Finset Point) (hA : IsPalette true A {1,3,20,21}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,20,21}) 729 9 (neighbors true {1,3,20,21}) = false := by decide
  exact of_search true {1,3,20,21} A hA h

theorem rep166 (A : Finset Point) (hA : IsPalette true A {1,3,20,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,20,23}) 729 9 (neighbors true {1,3,20,23}) = false := by decide
  exact of_search true {1,3,20,23} A hA h

theorem rep167 (A : Finset Point) (hA : IsPalette true A {1,3,20,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,20,24}) 729 9 (neighbors true {1,3,20,24}) = false := by decide
  exact of_search true {1,3,20,24} A hA h

theorem rep168 (A : Finset Point) (hA : IsPalette true A {1,3,20,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,20,26}) 729 9 (neighbors true {1,3,20,26}) = false := by decide
  exact of_search true {1,3,20,26} A hA h

theorem rep169 (A : Finset Point) (hA : IsPalette true A {1,3,21,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,21,24}) 729 9 (neighbors true {1,3,21,24}) = false := by decide
  exact of_search true {1,3,21,24} A hA h

theorem rep170 (A : Finset Point) (hA : IsPalette true A {1,3,21,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,21,25}) 729 9 (neighbors true {1,3,21,25}) = false := by decide
  exact of_search true {1,3,21,25} A hA h

theorem rep171 (A : Finset Point) (hA : IsPalette true A {1,3,21,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,21,26}) 729 9 (neighbors true {1,3,21,26}) = false := by decide
  exact of_search true {1,3,21,26} A hA h

theorem rep172 (A : Finset Point) (hA : IsPalette true A {1,3,23,24}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,23,24}) 729 9 (neighbors true {1,3,23,24}) = false := by decide
  exact of_search true {1,3,23,24} A hA h

theorem rep173 (A : Finset Point) (hA : IsPalette true A {1,3,23,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,23,25}) 729 9 (neighbors true {1,3,23,25}) = false := by decide
  exact of_search true {1,3,23,25} A hA h

theorem rep174 (A : Finset Point) (hA : IsPalette true A {1,3,24,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,24,25}) 729 9 (neighbors true {1,3,24,25}) = false := by decide
  exact of_search true {1,3,24,25} A hA h

theorem rep175 (A : Finset Point) (hA : IsPalette true A {1,3,25,26}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,3,25,26}) 729 9 (neighbors true {1,3,25,26}) = false := by decide
  exact of_search true {1,3,25,26} A hA h

theorem rep176 (A : Finset Point) (hA : IsPalette true A {1,6,7,8}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,7,8}) 729 9 (neighbors true {1,6,7,8}) = false := by decide
  exact of_search true {1,6,7,8} A hA h

theorem rep177 (A : Finset Point) (hA : IsPalette true A {1,6,7,9}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,7,9}) 729 9 (neighbors true {1,6,7,9}) = false := by decide
  exact of_search true {1,6,7,9} A hA h

theorem rep178 (A : Finset Point) (hA : IsPalette true A {1,6,7,13}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,7,13}) 729 9 (neighbors true {1,6,7,13}) = false := by decide
  exact of_search true {1,6,7,13} A hA h

theorem rep179 (A : Finset Point) (hA : IsPalette true A {1,6,7,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,7,14}) 729 9 (neighbors true {1,6,7,14}) = false := by decide
  exact of_search true {1,6,7,14} A hA h

theorem rep180 (A : Finset Point) (hA : IsPalette true A {1,6,7,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,7,16}) 729 9 (neighbors true {1,6,7,16}) = false := by decide
  exact of_search true {1,6,7,16} A hA h

theorem rep181 (A : Finset Point) (hA : IsPalette true A {1,6,7,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,7,20}) 729 9 (neighbors true {1,6,7,20}) = false := by decide
  exact of_search true {1,6,7,20} A hA h

theorem rep182 (A : Finset Point) (hA : IsPalette true A {1,6,7,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,7,22}) 729 9 (neighbors true {1,6,7,22}) = false := by decide
  exact of_search true {1,6,7,22} A hA h

theorem rep183 (A : Finset Point) (hA : IsPalette true A {1,6,7,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,7,25}) 729 9 (neighbors true {1,6,7,25}) = false := by decide
  exact of_search true {1,6,7,25} A hA h

theorem rep184 (A : Finset Point) (hA : IsPalette true A {1,6,9,10}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,9,10}) 729 9 (neighbors true {1,6,9,10}) = false := by decide
  exact of_search true {1,6,9,10} A hA h

theorem rep185 (A : Finset Point) (hA : IsPalette true A {1,6,9,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,9,14}) 729 9 (neighbors true {1,6,9,14}) = false := by decide
  exact of_search true {1,6,9,14} A hA h

theorem rep186 (A : Finset Point) (hA : IsPalette true A {1,6,9,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,9,20}) 729 9 (neighbors true {1,6,9,20}) = false := by decide
  exact of_search true {1,6,9,20} A hA h

theorem rep187 (A : Finset Point) (hA : IsPalette true A {1,6,9,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,9,23}) 729 9 (neighbors true {1,6,9,23}) = false := by decide
  exact of_search true {1,6,9,23} A hA h

theorem rep188 (A : Finset Point) (hA : IsPalette true A {1,6,9,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,9,25}) 729 9 (neighbors true {1,6,9,25}) = false := by decide
  exact of_search true {1,6,9,25} A hA h

theorem rep189 (A : Finset Point) (hA : IsPalette true A {1,6,10,16}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,10,16}) 729 9 (neighbors true {1,6,10,16}) = false := by decide
  exact of_search true {1,6,10,16} A hA h

theorem rep190 (A : Finset Point) (hA : IsPalette true A {1,6,10,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,10,23}) 729 9 (neighbors true {1,6,10,23}) = false := by decide
  exact of_search true {1,6,10,23} A hA h

theorem rep191 (A : Finset Point) (hA : IsPalette true A {1,6,10,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,10,25}) 729 9 (neighbors true {1,6,10,25}) = false := by decide
  exact of_search true {1,6,10,25} A hA h

theorem rep192 (A : Finset Point) (hA : IsPalette true A {1,6,13,14}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,13,14}) 729 9 (neighbors true {1,6,13,14}) = false := by decide
  exact of_search true {1,6,13,14} A hA h

theorem rep193 (A : Finset Point) (hA : IsPalette true A {1,6,13,22}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,13,22}) 729 9 (neighbors true {1,6,13,22}) = false := by decide
  exact of_search true {1,6,13,22} A hA h

theorem rep194 (A : Finset Point) (hA : IsPalette true A {1,6,13,25}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,13,25}) 729 9 (neighbors true {1,6,13,25}) = false := by decide
  exact of_search true {1,6,13,25} A hA h

theorem rep195 (A : Finset Point) (hA : IsPalette true A {1,6,14,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,14,20}) 729 9 (neighbors true {1,6,14,20}) = false := by decide
  exact of_search true {1,6,14,20} A hA h

theorem rep196 (A : Finset Point) (hA : IsPalette true A {1,6,16,20}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,16,20}) 729 9 (neighbors true {1,6,16,20}) = false := by decide
  exact of_search true {1,6,16,20} A hA h

theorem rep197 (A : Finset Point) (hA : IsPalette true A {1,6,20,23}) : A.card ≤ 9 := by
  have h : hasClique (adjacent true {1,6,20,23}) 729 9 (neighbors true {1,6,20,23}) = false := by decide
  exact of_search true {1,6,20,23} A hA h

end W50.F27FourPalette
#print axioms W50.F27FourPalette.rep165
#print axioms W50.F27FourPalette.rep166
#print axioms W50.F27FourPalette.rep167
#print axioms W50.F27FourPalette.rep168
#print axioms W50.F27FourPalette.rep169
#print axioms W50.F27FourPalette.rep170
#print axioms W50.F27FourPalette.rep171
#print axioms W50.F27FourPalette.rep172
#print axioms W50.F27FourPalette.rep173
#print axioms W50.F27FourPalette.rep174
#print axioms W50.F27FourPalette.rep175
#print axioms W50.F27FourPalette.rep176
#print axioms W50.F27FourPalette.rep177
#print axioms W50.F27FourPalette.rep178
#print axioms W50.F27FourPalette.rep179
#print axioms W50.F27FourPalette.rep180
#print axioms W50.F27FourPalette.rep181
#print axioms W50.F27FourPalette.rep182
#print axioms W50.F27FourPalette.rep183
#print axioms W50.F27FourPalette.rep184
#print axioms W50.F27FourPalette.rep185
#print axioms W50.F27FourPalette.rep186
#print axioms W50.F27FourPalette.rep187
#print axioms W50.F27FourPalette.rep188
#print axioms W50.F27FourPalette.rep189
#print axioms W50.F27FourPalette.rep190
#print axioms W50.F27FourPalette.rep191
#print axioms W50.F27FourPalette.rep192
#print axioms W50.F27FourPalette.rep193
#print axioms W50.F27FourPalette.rep194
#print axioms W50.F27FourPalette.rep195
#print axioms W50.F27FourPalette.rep196
#print axioms W50.F27FourPalette.rep197
