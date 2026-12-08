import F9FourPaletteCore

namespace W50.F9FourPalette
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem palette60 (A : Finset Point) (hA : IsPalette A {3,4,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 76,point 72,point 44,point 40,point 36,point 8,point 4}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({3,4,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {3,4,7,8} A B hA hb hd

theorem palette61 (A : Finset Point) (hA : IsPalette A {3,5,6,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 79,point 78,point 41,point 40,point 39,point 2,point 1}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({3,5,6,7} : Finset (Fin 9)) := by decide
  exact of_packing {3,5,6,7} A B hA hb hd

theorem palette62 (A : Finset Point) (hA : IsPalette A {3,5,6,8}) : A.card ≤ 9 := by
  have h : maxClique (adjacent {3,5,6,8}) 81 (neighbors {3,5,6,8}) ≤ 8 := by decide
  exact of_search {3,5,6,8} A hA h

theorem palette63 (A : Finset Point) (hA : IsPalette A {3,5,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 70,point 61,point 50,point 41,point 32,point 18,point 9}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({3,5,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {3,5,7,8} A B hA hb hd

theorem palette64 (A : Finset Point) (hA : IsPalette A {3,6,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 77,point 74,point 68,point 62,point 42,point 37,point 4}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({3,6,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {3,6,7,8} A B hA hb hd

theorem palette65 (A : Finset Point) (hA : IsPalette A {4,5,6,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 67,point 54,point 53,point 40,point 27,point 26,point 13}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({4,5,6,7} : Finset (Fin 9)) := by decide
  exact of_packing {4,5,6,7} A B hA hb hd

theorem palette66 (A : Finset Point) (hA : IsPalette A {4,5,6,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 69,point 60,point 48,point 39,point 30,point 18,point 9}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({4,5,6,8} : Finset (Fin 9)) := by decide
  exact of_packing {4,5,6,8} A B hA hb hd

theorem palette67 (A : Finset Point) (hA : IsPalette A {4,5,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 70,point 60,point 50,point 40,point 30,point 20,point 10}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({4,5,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {4,5,7,8} A B hA hb hd

theorem palette68 (A : Finset Point) (hA : IsPalette A {4,6,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 63,point 57,point 45,point 39,point 33,point 21,point 15}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({4,6,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {4,6,7,8} A B hA hb hd

theorem palette69 (A : Finset Point) (hA : IsPalette A {5,6,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 63,point 58,point 45,point 40,point 35,point 22,point 17}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({5,6,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {5,6,7,8} A B hA hb hd

end W50.F9FourPalette
#print axioms W50.F9FourPalette.palette60
#print axioms W50.F9FourPalette.palette61
#print axioms W50.F9FourPalette.palette62
#print axioms W50.F9FourPalette.palette63
#print axioms W50.F9FourPalette.palette64
#print axioms W50.F9FourPalette.palette65
#print axioms W50.F9FourPalette.palette66
#print axioms W50.F9FourPalette.palette67
#print axioms W50.F9FourPalette.palette68
#print axioms W50.F9FourPalette.palette69
