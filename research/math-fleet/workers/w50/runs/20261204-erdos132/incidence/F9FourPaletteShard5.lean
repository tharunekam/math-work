import F9FourPaletteCore

namespace W50.F9FourPalette
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem palette50 (A : Finset Point) (hA : IsPalette A {2,4,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 63,point 57,point 45,point 39,point 33,point 21,point 15}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,4,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {2,4,7,8} A B hA hb hd

theorem palette51 (A : Finset Point) (hA : IsPalette A {2,5,6,7}) : A.card ≤ 9 := by
  have h : maxClique (adjacent {2,5,6,7}) 81 (neighbors {2,5,6,7}) ≤ 8 := by decide
  exact of_search {2,5,6,7} A hA h

theorem palette52 (A : Finset Point) (hA : IsPalette A {2,5,6,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 66,point 56,point 51,point 41,point 28,point 26,point 13}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,5,6,8} : Finset (Fin 9)) := by decide
  exact of_packing {2,5,6,8} A B hA hb hd

theorem palette53 (A : Finset Point) (hA : IsPalette A {2,5,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 70,point 61,point 50,point 41,point 32,point 18,point 9}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,5,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {2,5,7,8} A B hA hb hd

theorem palette54 (A : Finset Point) (hA : IsPalette A {2,6,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 75,point 74,point 42,point 41,point 37,point 8,point 4}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,6,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {2,6,7,8} A B hA hb hd

theorem palette55 (A : Finset Point) (hA : IsPalette A {3,4,5,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 78,point 53,point 51,point 25,point 14,point 9,point 5}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({3,4,5,6} : Finset (Fin 9)) := by decide
  exact of_packing {3,4,5,6} A B hA hb hd

theorem palette56 (A : Finset Point) (hA : IsPalette A {3,4,5,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 71,point 61,point 49,point 39,point 32,point 20,point 10}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({3,4,5,7} : Finset (Fin 9)) := by decide
  exact of_packing {3,4,5,7} A B hA hb hd

theorem palette57 (A : Finset Point) (hA : IsPalette A {3,4,5,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 69,point 61,point 48,point 40,point 32,point 19,point 11}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({3,4,5,8} : Finset (Fin 9)) := by decide
  exact of_packing {3,4,5,8} A B hA hb hd

theorem palette58 (A : Finset Point) (hA : IsPalette A {3,4,6,7}) : A.card ≤ 9 := by
  have h : maxClique (adjacent {3,4,6,7}) 81 (neighbors {3,4,6,7}) ≤ 8 := by decide
  exact of_search {3,4,6,7} A hA h

theorem palette59 (A : Finset Point) (hA : IsPalette A {3,4,6,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 75,point 73,point 42,point 40,point 38,point 7,point 5}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({3,4,6,8} : Finset (Fin 9)) := by decide
  exact of_packing {3,4,6,8} A B hA hb hd

end W50.F9FourPalette
#print axioms W50.F9FourPalette.palette50
#print axioms W50.F9FourPalette.palette51
#print axioms W50.F9FourPalette.palette52
#print axioms W50.F9FourPalette.palette53
#print axioms W50.F9FourPalette.palette54
#print axioms W50.F9FourPalette.palette55
#print axioms W50.F9FourPalette.palette56
#print axioms W50.F9FourPalette.palette57
#print axioms W50.F9FourPalette.palette58
#print axioms W50.F9FourPalette.palette59
