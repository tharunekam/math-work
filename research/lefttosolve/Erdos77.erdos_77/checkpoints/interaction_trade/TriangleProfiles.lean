import TriangleSharpness

namespace Erdos77TriangleProfiles

open Erdos77TriangleSharpness

/-- The two old endpoints are 2,3, the two new endpoints are 4,1, and
vertex 0 is retained. A selected interface pair is painted blue. -/
def repaint5 (S : Grid Bool) (i j : Fin 5) : Bool :=
  let pair := (min i.val j.val, max i.val j.val)
  if pair = (2,4) then !S.tl else if pair = (1,2) then !S.tr
  else if pair = (3,4) then !S.bl else if pair = (1,3) then !S.br
  else cycle5 i j

set_option maxRecDepth 8192 in
/-- The four row/column clauses describe the full five-vertex replacement
for every assignment, including triples using the retained vertex. -/
theorem repaint5_full_model (S : Grid Bool) :
    (∀ i j k : Fin 5, i < j → j < k →
      ¬ (repaint5 S i j = repaint5 S i k ∧ repaint5 S i k = repaint5 S j k)) ↔
      hits S = true ∧ safe S = true := by
  obtain ⟨a,b,c,d⟩ := S
  decide +revert

theorem repaint5_matching_eq_cycle (i j : Fin 5) : repaint5 matching i j = cycle5 i j := by
  decide +revert

#print axioms repaint5_full_model
#print axioms repaint5_matching_eq_cycle

/-- In a one-row interface, the red path is 3-1-2-4 and the blue path is
1-4-3-2. The unique good covers consist of their internal vertices. -/
def pathHitRed (a b c d : Bool) : Bool := (a || b) && (a || c) && (b || d)
def pathHitBlue (a b c d : Bool) : Bool := (a || d) && (c || d) && (b || c)
def pathSafeBlue (a b c d : Bool) : Bool := !((a && d) || (c && d) || (b && c))
def pathSafeRed (a b c d : Bool) : Bool := !((a && b) || (a && c) || (b && d))

theorem path_good_covers (a b c d : Bool) :
    ((pathHitRed a b c d && pathSafeBlue a b c d) = true ↔
      a = true ∧ b = true ∧ c = false ∧ d = false) ∧
    ((pathHitBlue a b c d && pathSafeRed a b c d) = true ↔
      a = false ∧ b = false ∧ c = true ∧ d = true) := by
  decide +revert

theorem path_bad_competitors :
    pathHitRed true false false true = true ∧ pathHitRed false true true false = true ∧
    pathHitBlue false true false true = true ∧ pathHitBlue true false true false = true := by
  decide

/-- Strictly beating the four bad competitors in the two orientations gives
a strict cycle of costs. This holds for arbitrary real pair weights. -/
theorem path_no_common_profile (a b c d : ℝ)
    (red₁ : a+b < a+d) (red₂ : a+b < c+b)
    (blue₁ : c+d < b+d) (blue₂ : d+c < a+c) : False := by
  have hbd : b < d := lt_of_add_lt_add_left red₁
  have hac : a < c := lt_of_add_lt_add_right red₂
  have hcb : c < b := lt_of_add_lt_add_right blue₁
  have hda : d < a := lt_of_add_lt_add_right blue₂
  exact (lt_irrefl a) (((hac.trans hcb).trans hbd).trans hda)

#print axioms path_good_covers
#print axioms path_bad_competitors
#print axioms path_no_common_profile

/-- The six variables in the representative with two old and three new
endpoints. The old edge is red and the red path on the new vertices is x-y-z. -/
structure Six where
  ax : Bool
  ay : Bool
  az : Bool
  bx : Bool
  by_ : Bool
  bz : Bool
  deriving DecidableEq

def hitRed23 (t : Six) : Bool :=
  (t.ax || t.bx) && (t.ay || t.by_) && (t.az || t.bz) &&
    (t.ax || t.ay) && (t.ay || t.az) && (t.bx || t.by_) && (t.by_ || t.bz)
def safeBlue23 (t : Six) : Bool := !((t.ax && t.az) || (t.bx && t.bz))
def hitBlue23 (t : Six) : Bool := (t.ax || t.az) && (t.bx || t.bz)
def safeRed23 (t : Six) : Bool :=
  !((t.ax && t.bx) || (t.ay && t.by_) || (t.az && t.bz) ||
    (t.ax && t.ay) || (t.ay && t.az) || (t.bx && t.by_) || (t.by_ && t.bz))

def charge (b : Bool) (w : Nat) : Nat := if b then w else 0

def cost23 (t : Six) : Nat :=
  charge t.ax 1 + charge t.ay 1 + charge t.az 5 +
    charge t.bx 5 + charge t.by_ 1 + charge t.bz 1

def red23 : Six := ⟨true,true,false,false,true,true⟩
def blue23 : Six := ⟨true,false,false,false,false,true⟩

theorem good23 :
    (hitRed23 red23 && safeBlue23 red23 && hitBlue23 blue23 && safeRed23 blue23) = true := by
  decide

theorem common_min23 (T : Six) :
    (hitRed23 T = true → T ≠ red23 → cost23 red23 < cost23 T) ∧
    (hitBlue23 T = true → T ≠ blue23 → cost23 blue23 < cost23 T) := by
  obtain ⟨a,b,c,d,e,f⟩ := T
  decide +revert

/-- With one old, three new and one retained vertex, choose old 0 and retained
1 in the red cycle. The new vertices 2,3,4 carry respective costs 3,1,2. -/
def hitRed13 (a b c : Bool) : Bool := a && (a || b) && (b || c)
def safeBlue13 (a c : Bool) : Bool := !(a && c)
def hitBlue13 (a c : Bool) : Bool := a || c
def safeRed13 (a b c : Bool) : Bool := !(a || (a && b) || (b && c))
def cost13 (a b c : Bool) : Nat := charge a 3 + charge b 1 + charge c 2

theorem good13 :
    (hitRed13 true true false && safeBlue13 true false &&
      hitBlue13 false true && safeRed13 false false true) = true := by decide

theorem common_min13 (a b c : Bool) :
    (hitRed13 a b c = true → (a,b,c) ≠ (true,true,false) →
      cost13 true true false < cost13 a b c) ∧
    (hitBlue13 a c = true → (a,b,c) ≠ (false,false,true) →
      cost13 false false true < cost13 a b c) := by decide +revert

#print axioms good23
#print axioms common_min23
#print axioms good13
#print axioms common_min13

end Erdos77TriangleProfiles
