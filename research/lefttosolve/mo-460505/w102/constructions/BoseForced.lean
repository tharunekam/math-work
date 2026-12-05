prelude
import Init.Data.List.Basic
import Init.NotationExtra
import Init.Data.Nat.Lemmas

namespace BoseForced
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def addAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (a % 3 + b % 3) % 3 + 3 * addAux n (a / 3) (b / 3)
def add (a b : Nat) := addAux 7 a b
def neg (a : Nat) := add a a
def seeds : List (Nat × Nat × Nat) :=
  [(81,933,28), (3,0,244), (27,81,730), (453,933,730), (729,3,10), (81,9,4), (729,9,82), (0,453,82), (27,933,454), (243,9,454), (243,729,934), (453,9,934)]

/-- Translate an ordered seed so its first point becomes x. -/
def isTranslate (x y z a b c : Nat) : Bool :=
  let t := add x (neg a)
  add t b == y && add t c == z

def prescribed (x y z : Nat) : Bool := seeds.any fun (a,b,c) =>
  isTranslate x y z a b c || isTranslate x y z a c b ||
  isTranslate x y z b a c || isTranslate x y z b c a ||
  isTranslate x y z c a b || isTranslate x y z c b a

/-- In every extension of the prescribed lines, a closed set containing the
three displayed labels contains all 28 pairwise distinct labels below.
No choices for the remaining geometric lines enter this proof. -/
def forcedPoints : List Nat := [0, 3, 26, 244, 752, 160, 1710, 895, 192, 1642, 1727, 687, 1799, 82, 453, 394, 2135, 628, 880, 245, 11, 506, 233, 746, 879, 1706, 83, 138]
theorem distinct_points : forcedPoints.Nodup := by decide
theorem point_count : forcedPoints.length = 28 := rfl
theorem forced_members (C : Nat → Prop) (closed : ∀ (x y z : Nat), prescribed x y z = true → C x → C y → C z)
    (h0 : C 0) (h3 : C 3) (h26 : C 26) :
    C 0 ∧ C 3 ∧ C 26 ∧ C 244 ∧ C 752 ∧ C 160 ∧ C 1710 ∧ C 895 ∧ C 192 ∧ C 1642 ∧ C 1727 ∧ C 687 ∧ C 1799 ∧ C 82 ∧ C 453 ∧ C 394 ∧ C 2135 ∧ C 628 ∧ C 880 ∧ C 245 ∧ C 11 ∧ C 506 ∧ C 233 ∧ C 746 ∧ C 879 ∧ C 1706 ∧ C 83 ∧ C 138 := by
  have h244 : C 244 := closed 3 0 244 (by decide) h3 h0
  have h752 : C 752 := closed 26 3 752 (by decide) h26 h3
  have h160 : C 160 := closed 752 244 160 (by decide) h752 h244
  have h1710 : C 1710 := closed 160 3 1710 (by decide) h160 h3
  have h895 : C 895 := closed 160 26 895 (by decide) h160 h26
  have h192 : C 192 := closed 895 3 192 (by decide) h895 h3
  have h1642 : C 1642 := closed 895 752 1642 (by decide) h895 h752
  have h1727 : C 1727 := closed 192 26 1727 (by decide) h192 h26
  have h687 : C 687 := closed 192 160 687 (by decide) h192 h160
  have h1799 : C 1799 := closed 1727 1710 1799 (by decide) h1727 h1710
  have h82 : C 82 := closed 1799 1642 82 (by decide) h1799 h1642
  have h453 : C 453 := closed 82 0 453 (by decide) h82 h0
  have h394 : C 394 := closed 453 192 394 (by decide) h453 h192
  have h2135 : C 2135 := closed 453 1727 2135 (by decide) h453 h1727
  have h628 : C 628 := closed 453 687 628 (by decide) h453 h687
  have h880 : C 880 := closed 394 752 880 (by decide) h394 h752
  have h245 : C 245 := closed 394 160 245 (by decide) h394 h160
  have h11 : C 11 := closed 628 160 11 (by decide) h628 h160
  have h506 : C 506 := closed 628 394 506 (by decide) h628 h394
  have h233 : C 233 := closed 880 160 233 (by decide) h880 h160
  have h746 : C 746 := closed 880 1642 746 (by decide) h880 h1642
  have h879 : C 879 := closed 245 752 879 (by decide) h245 h752
  have h1706 : C 1706 := closed 245 1710 1706 (by decide) h245 h1710
  have h83 : C 83 := closed 11 3 83 (by decide) h11 h3
  have h138 : C 138 := closed 11 1727 138 (by decide) h11 h1727
  exact ⟨h0, h3, h26, h244, h752, h160, h1710, h895, h192, h1642, h1727, h687, h1799, h82, h453, h394, h2135, h628, h880, h245, h11, h506, h233, h746, h879, h1706, h83, h138⟩

end BoseForced
#print axioms BoseForced.distinct_points
#print axioms BoseForced.point_count
#print axioms BoseForced.forced_members
