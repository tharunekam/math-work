module
prelude
public import Init.Data.Fin.Fold
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Lemmas

@[expose] public section
namespace W868.FlankPalette

abbrev F := Fin 3
abbrev Colour := Fin 4

/-- The edge source values at positions one, two and three of its positive generator. -/
def colour (p q s : F) : Colour :=
  let table : List Colour := [0,0,0,1,0,1,2,1,2,0,0,0,3,3,1,0,2,2,2,1,3,3,3,1,2,3,2]
  table.getD (p.val + 3*q.val + 9*s.val) 0

def split (x y z : Colour) : Bool := x != y || y != z

theorem separates_affine_lines : ∀ p q s : F,
    split (colour p q s) (colour (p+1) (q+2) (s+1)) (colour (p+2) (q+1) (s+2)) = true := by
  decide

/-- The smaller- and larger-middle summands have first three coordinates
(a,p,q) and (p,q,s), and their sum has (a,s,h). The colour test checks
both orders of adding the summands and every possible initial coordinate value. -/
def test (a p q s h : F) : Bool :=
  let addSmallFirst := split (colour a p q) (colour (p+2) (q+1) (s+1)) (colour a s h)
  let addLargeFirst := split (colour p q s) (colour a (p+1) (q+2)) (colour a s h)
  addSmallFirst && addLargeFirst

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem separates_transitive_triangles : ∀ a p q s h : F, test a p q s h = true := by
  decide

end W868.FlankPalette

#print axioms W868.FlankPalette.separates_affine_lines
#print axioms W868.FlankPalette.separates_transitive_triangles
