import F9FourPaletteCore

namespace W50.F9FourPalette
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem palette0 (A : Finset Point) (hA : IsPalette A {1,2,3,4}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 74,point 73,point 72,point 38,point 37,point 36,point 2,point 1}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,3,4} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,3,4} A B hA hb hd

theorem palette1 (A : Finset Point) (hA : IsPalette A {1,2,3,5}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 77,point 72,point 43,point 41,point 36,point 7,point 5}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,3,5} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,3,5} A B hA hb hd

theorem palette2 (A : Finset Point) (hA : IsPalette A {1,2,3,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 67,point 55,point 53,point 41,point 29,point 24,point 12}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,3,6} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,3,6} A B hA hb hd

theorem palette3 (A : Finset Point) (hA : IsPalette A {1,2,3,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 74,point 73,point 72,point 38,point 37,point 36,point 2,point 1}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,3,7} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,3,7} A B hA hb hd

theorem palette4 (A : Finset Point) (hA : IsPalette A {1,2,3,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 77,point 72,point 43,point 41,point 36,point 7,point 5}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,3,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,3,8} A B hA hb hd

theorem palette5 (A : Finset Point) (hA : IsPalette A {1,2,4,5}) : A.card ≤ 9 := by
  have h : maxClique (adjacent {1,2,4,5}) 81 (neighbors {1,2,4,5}) ≤ 8 := by decide
  exact of_search {1,2,4,5} A hA h

theorem palette6 (A : Finset Point) (hA : IsPalette A {1,2,4,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 74,point 67,point 60,point 53,point 37,point 30,point 23,point 16}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,4,6} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,4,6} A B hA hb hd

theorem palette7 (A : Finset Point) (hA : IsPalette A {1,2,4,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 74,point 73,point 72,point 71,point 67,point 61,point 57,point 38}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,4,7} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,4,7} A B hA hb hd

theorem palette8 (A : Finset Point) (hA : IsPalette A {1,2,4,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 74,point 66,point 61,point 51,point 37,point 32,point 22,point 17}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,4,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,4,8} A B hA hb hd

theorem palette9 (A : Finset Point) (hA : IsPalette A {1,2,5,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 66,point 56,point 51,point 41,point 28,point 26,point 13}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,5,6} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,5,6} A B hA hb hd

end W50.F9FourPalette
#print axioms W50.F9FourPalette.palette0
#print axioms W50.F9FourPalette.palette1
#print axioms W50.F9FourPalette.palette2
#print axioms W50.F9FourPalette.palette3
#print axioms W50.F9FourPalette.palette4
#print axioms W50.F9FourPalette.palette5
#print axioms W50.F9FourPalette.palette6
#print axioms W50.F9FourPalette.palette7
#print axioms W50.F9FourPalette.palette8
#print axioms W50.F9FourPalette.palette9
