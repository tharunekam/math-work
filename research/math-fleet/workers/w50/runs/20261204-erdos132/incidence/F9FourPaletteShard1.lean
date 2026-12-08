import F9FourPaletteCore

namespace W50.F9FourPalette
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem palette10 (A : Finset Point) (hA : IsPalette A {1,2,5,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 71,point 60,point 49,point 41,point 30,point 19,point 11}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,5,7} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,5,7} A B hA hb hd

theorem palette11 (A : Finset Point) (hA : IsPalette A {1,2,5,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 77,point 72,point 51,point 48,point 43,point 22,point 19}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,5,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,5,8} A B hA hb hd

theorem palette12 (A : Finset Point) (hA : IsPalette A {1,2,6,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 74,point 67,point 60,point 53,point 37,point 30,point 23,point 16}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,6,7} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,6,7} A B hA hb hd

theorem palette13 (A : Finset Point) (hA : IsPalette A {1,2,6,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 66,point 56,point 51,point 41,point 28,point 26,point 13}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,2,6,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,2,6,8} A B hA hb hd

theorem palette14 (A : Finset Point) (hA : IsPalette A {1,2,7,8}) : A.card ≤ 9 := by
  have h : maxClique (adjacent {1,2,7,8}) 81 (neighbors {1,2,7,8}) ≤ 8 := by decide
  exact of_search {1,2,7,8} A hA h

theorem palette15 (A : Finset Point) (hA : IsPalette A {1,3,4,5}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 69,point 61,point 48,point 40,point 32,point 19,point 11}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,3,4,5} : Finset (Fin 9)) := by decide
  exact of_packing {1,3,4,5} A B hA hb hd

theorem palette16 (A : Finset Point) (hA : IsPalette A {1,3,4,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 66,point 55,point 51,point 40,point 29,point 25,point 14}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,3,4,6} : Finset (Fin 9)) := by decide
  exact of_packing {1,3,4,6} A B hA hb hd

theorem palette17 (A : Finset Point) (hA : IsPalette A {1,3,4,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 76,point 72,point 44,point 40,point 36,point 8,point 4}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,3,4,7} : Finset (Fin 9)) := by decide
  exact of_packing {1,3,4,7} A B hA hb hd

theorem palette18 (A : Finset Point) (hA : IsPalette A {1,3,4,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 76,point 72,point 44,point 40,point 36,point 8,point 4}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,3,4,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,3,4,8} A B hA hb hd

theorem palette19 (A : Finset Point) (hA : IsPalette A {1,3,5,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 66,point 55,point 51,point 40,point 29,point 25,point 14}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,3,5,6} : Finset (Fin 9)) := by decide
  exact of_packing {1,3,5,6} A B hA hb hd

end W50.F9FourPalette
#print axioms W50.F9FourPalette.palette10
#print axioms W50.F9FourPalette.palette11
#print axioms W50.F9FourPalette.palette12
#print axioms W50.F9FourPalette.palette13
#print axioms W50.F9FourPalette.palette14
#print axioms W50.F9FourPalette.palette15
#print axioms W50.F9FourPalette.palette16
#print axioms W50.F9FourPalette.palette17
#print axioms W50.F9FourPalette.palette18
#print axioms W50.F9FourPalette.palette19
