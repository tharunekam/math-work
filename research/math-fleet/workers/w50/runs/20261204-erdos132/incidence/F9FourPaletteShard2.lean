import F9FourPaletteCore

namespace W50.F9FourPalette
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem palette20 (A : Finset Point) (hA : IsPalette A {1,3,5,7}) : A.card ≤ 9 := by
  have h : maxClique (adjacent {1,3,5,7}) 81 (neighbors {1,3,5,7}) ≤ 8 := by decide
  exact of_search {1,3,5,7} A hA h

theorem palette21 (A : Finset Point) (hA : IsPalette A {1,3,5,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 69,point 61,point 48,point 40,point 32,point 19,point 11}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,3,5,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,3,5,8} A B hA hb hd

theorem palette22 (A : Finset Point) (hA : IsPalette A {1,3,6,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 77,point 74,point 43,point 40,point 37,point 6,point 3}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,3,6,7} : Finset (Fin 9)) := by decide
  exact of_packing {1,3,6,7} A B hA hb hd

theorem palette23 (A : Finset Point) (hA : IsPalette A {1,3,6,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 77,point 74,point 43,point 40,point 37,point 6,point 3}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,3,6,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,3,6,8} A B hA hb hd

theorem palette24 (A : Finset Point) (hA : IsPalette A {1,3,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 77,point 74,point 43,point 40,point 37,point 6,point 3}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,3,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,3,7,8} A B hA hb hd

theorem palette25 (A : Finset Point) (hA : IsPalette A {1,4,5,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 67,point 54,point 53,point 40,point 27,point 26,point 13}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,4,5,6} : Finset (Fin 9)) := by decide
  exact of_packing {1,4,5,6} A B hA hb hd

theorem palette26 (A : Finset Point) (hA : IsPalette A {1,4,5,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 67,point 54,point 53,point 40,point 27,point 26,point 13}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,4,5,7} : Finset (Fin 9)) := by decide
  exact of_packing {1,4,5,7} A B hA hb hd

theorem palette27 (A : Finset Point) (hA : IsPalette A {1,4,5,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 69,point 61,point 48,point 40,point 32,point 19,point 11}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,4,5,8} : Finset (Fin 9)) := by decide
  exact of_packing {1,4,5,8} A B hA hb hd

theorem palette28 (A : Finset Point) (hA : IsPalette A {1,4,6,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 80,point 67,point 54,point 53,point 40,point 27,point 26,point 13}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({1,4,6,7} : Finset (Fin 9)) := by decide
  exact of_packing {1,4,6,7} A B hA hb hd

theorem palette29 (A : Finset Point) (hA : IsPalette A {1,4,6,8}) : A.card ≤ 9 := by
  have h : maxClique (adjacent {1,4,6,8}) 81 (neighbors {1,4,6,8}) ≤ 8 := by decide
  exact of_search {1,4,6,8} A hA h

end W50.F9FourPalette
#print axioms W50.F9FourPalette.palette20
#print axioms W50.F9FourPalette.palette21
#print axioms W50.F9FourPalette.palette22
#print axioms W50.F9FourPalette.palette23
#print axioms W50.F9FourPalette.palette24
#print axioms W50.F9FourPalette.palette25
#print axioms W50.F9FourPalette.palette26
#print axioms W50.F9FourPalette.palette27
#print axioms W50.F9FourPalette.palette28
#print axioms W50.F9FourPalette.palette29
