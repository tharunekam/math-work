import F9FourPaletteCore

namespace W50.F9FourPalette
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem palette30 (A : Finset Point) (hA : IsPalette A {1,4,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 76,point 72,point 44,point 40,point 36,point 8,point 4}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,4,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,4,7,8} A B hA hb hd

theorem palette31 (A : Finset Point) (hA : IsPalette A {1,5,6,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 79,point 57,point 54,point 33,point 17,point 16,point 3}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,5,6,7} : Finset (Fin 9)) := by decide
  exact of_packing {1,5,6,7} A B hA hb hd

theorem palette32 (A : Finset Point) (hA : IsPalette A {1,5,6,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 63,point 58,point 45,point 40,point 35,point 22,point 17}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,5,6,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,5,6,8} A B hA hb hd

theorem palette33 (A : Finset Point) (hA : IsPalette A {1,5,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 63,point 58,point 45,point 40,point 35,point 22,point 17}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,5,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,5,7,8} A B hA hb hd

theorem palette34 (A : Finset Point) (hA : IsPalette A {1,6,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 77,point 74,point 43,point 40,point 37,point 6,point 3}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,6,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,6,7,8} A B hA hb hd

theorem palette35 (A : Finset Point) (hA : IsPalette A {2,3,4,5}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 71,point 61,point 49,point 39,point 32,point 20,point 10}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,3,4,5} : Finset (Fin 9)) := by decide
  exact of_packing {2,3,4,5} A B hA hb hd

theorem palette36 (A : Finset Point) (hA : IsPalette A {2,3,4,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 67,point 56,point 53,point 39,point 28,point 25,point 14}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,3,4,6} : Finset (Fin 9)) := by decide
  exact of_packing {2,3,4,6} A B hA hb hd

theorem palette37 (A : Finset Point) (hA : IsPalette A {2,3,4,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 71,point 61,point 49,point 39,point 32,point 20,point 10}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,3,4,7} : Finset (Fin 9)) := by decide
  exact of_packing {2,3,4,7} A B hA hb hd

theorem palette38 (A : Finset Point) (hA : IsPalette A {2,3,4,8}) : A.card ≤ 9 := by
  have h : maxClique (adjacent {2,3,4,8}) 81 (neighbors {2,3,4,8}) ≤ 8 := by decide
  exact of_search {2,3,4,8} A hA h

theorem palette39 (A : Finset Point) (hA : IsPalette A {2,3,5,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 67,point 56,point 53,point 39,point 28,point 25,point 14}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,3,5,6} : Finset (Fin 9)) := by decide
  exact of_packing {2,3,5,6} A B hA hb hd

end W50.F9FourPalette
#print axioms W50.F9FourPalette.palette30
#print axioms W50.F9FourPalette.palette31
#print axioms W50.F9FourPalette.palette32
#print axioms W50.F9FourPalette.palette33
#print axioms W50.F9FourPalette.palette34
#print axioms W50.F9FourPalette.palette35
#print axioms W50.F9FourPalette.palette36
#print axioms W50.F9FourPalette.palette37
#print axioms W50.F9FourPalette.palette38
#print axioms W50.F9FourPalette.palette39
