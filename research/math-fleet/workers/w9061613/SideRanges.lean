import Std

namespace PentominoHoleExclusions

theorem nine_small_sides (n tiles : Nat) (hn : 17 ≤ n) (small : n < 30)
    (area_eq : 9 + 5 * tiles = n ^ 2) :
    n ∈ ([17, 18, 22, 23, 27, 28] : List Nat) := by
  have residue : n ^ 2 % 5 = 4 := by omega
  have checked : ∀ m : Fin 30, 17 ≤ m.val → m.val ^ 2 % 5 = 4 →
      m.val ∈ ([17, 18, 22, 23, 27, 28] : List Nat) := by decide
  exact checked ⟨n, small⟩ hn residue

theorem ten_small_sides (n tiles : Nat) (hn : 17 ≤ n) (small : n < 50)
    (area_eq : 10 + 5 * tiles = n ^ 2) :
    n ∈ ([20, 25, 30, 35, 40, 45] : List Nat) := by
  have residue : n ^ 2 % 5 = 0 := by omega
  have checked : ∀ m : Fin 50, 17 ≤ m.val → m.val ^ 2 % 5 = 0 →
      m.val ∈ ([20, 25, 30, 35, 40, 45] : List Nat) := by decide
  exact checked ⟨n, small⟩ hn residue

theorem eleven_small_sides (n tiles : Nat) (hn : 17 ≤ n) (small : n < 68)
    (area_eq : 11 + 5 * tiles = n ^ 2) :
    n ∈ ([19, 21, 24, 26, 29, 31, 34, 36, 39, 41, 44, 46, 49, 51, 54, 56, 59, 61, 64, 66] : List Nat) := by
  have residue : n ^ 2 % 5 = 1 := by omega
  have checked : ∀ m : Fin 68, 17 ≤ m.val → m.val ^ 2 % 5 = 1 →
      m.val ∈ ([19, 21, 24, 26, 29, 31, 34, 36, 39, 41, 44, 46, 49, 51, 54, 56, 59, 61, 64, 66] : List Nat) := by decide
  exact checked ⟨n, small⟩ hn residue

end PentominoHoleExclusions

#print axioms PentominoHoleExclusions.nine_small_sides
#print axioms PentominoHoleExclusions.ten_small_sides
#print axioms PentominoHoleExclusions.eleven_small_sides
