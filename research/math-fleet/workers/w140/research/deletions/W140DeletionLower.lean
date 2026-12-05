import PlanarSupport

/-! Lower bound for the four-family deletion theorem of the W140 Erdős 107 step. -/

namespace W140Deletions
open W126Planar

abbrev Sign := Fin 16 × Fin 16 × Fin 16 × Bool

def pins : List Sign :=
  [(6,7,8,true), (7,8,9,false), (6,7,9,false), (6,8,9,false),
   (4,5,6,true), (8,10,11,true), (11,12,13,true)]

def matchesPin (p : Points) (hole : Fin 16) (s : Sign) : Bool :=
  let (a,b,c,t) := s
  hole == a || hole == b || hole == c ||
    (positive p (eraseIndex hole a) (eraseIndex hole b) (eraseIndex hole c) == t)

def pinned (p : Points) (hole : Fin 16) : Bool := pins.all (matchesPin p hole)

def CoversHole (p : Points) (hole : Fin 16) : Prop :=
  Realizes p ∧ pinned p hole = true

private theorem extract {p : Points} {h : Fin 16} (fit : CoversHole p h)
    (s : Sign) (hs : s ∈ pins) : matchesPin p h s = true :=
  List.all_eq_true.mp fit.2 s hs

private theorem bit0_3_4_5 {p : Points} (fit : CoversHole p 0) :
    positive p 3 4 5 = true := by
  have hit := extract fit (4,5,6,true) (by decide +kernel)
  change (positive p 3 4 5 == true) = true at hit
  simpa using hit

private theorem bit0_5_6_7 {p : Points} (fit : CoversHole p 0) :
    positive p 5 6 7 = true := by
  have hit := extract fit (6,7,8,true) (by decide +kernel)
  change (positive p 5 6 7 == true) = true at hit
  simpa using hit

private theorem bit0_6_7_8 {p : Points} (fit : CoversHole p 0) :
    positive p 6 7 8 = false := by
  have hit := extract fit (7,8,9,false) (by decide +kernel)
  change (positive p 6 7 8 == false) = true at hit
  simpa using hit

private theorem bit7_4_5_6 {p : Points} (fit : CoversHole p 7) :
    positive p 4 5 6 = true := by
  have hit := extract fit (4,5,6,true) (by decide +kernel)
  change (positive p 4 5 6 == true) = true at hit
  simpa using hit

private theorem bit7_6_7_8 {p : Points} (fit : CoversHole p 7) :
    positive p 6 7 8 = false := by
  have hit := extract fit (6,8,9,false) (by decide +kernel)
  change (positive p 6 7 8 == false) = true at hit
  simpa using hit

private theorem bit9_10_11_12 {p : Points} (fit : CoversHole p 9) :
    positive p 10 11 12 = true := by
  have hit := extract fit (11,12,13,true) (by decide +kernel)
  change (positive p 10 11 12 == true) = true at hit
  simpa using hit

private theorem bit9_6_7_8 {p : Points} (fit : CoversHole p 9) :
    positive p 6 7 8 = true := by
  have hit := extract fit (6,7,8,true) (by decide +kernel)
  change (positive p 6 7 8 == true) = true at hit
  simpa using hit

private theorem bit14_8_10_11 {p : Points} (fit : CoversHole p 14) :
    positive p 8 10 11 = true := by
  have hit := extract fit (8,10,11,true) (by decide +kernel)
  change (positive p 8 10 11 == true) = true at hit
  simpa using hit

private theorem bit14_11_12_13 {p : Points} (fit : CoversHole p 14) :
    positive p 11 12 13 = true := by
  have hit := extract fit (11,12,13,true) (by decide +kernel)
  change (positive p 11 12 13 == true) = true at hit
  simpa using hit

private theorem bit14_6_7_8 {p : Points} (fit : CoversHole p 14) :
    positive p 6 7 8 = true := by
  have hit := extract fit (6,7,8,true) (by decide +kernel)
  change (positive p 6 7 8 == true) = true at hit
  simpa using hit

private theorem exclude0_7 (p : Points) (a : CoversHole p 0) (b : CoversHole p 7) : False := by
  have impossible := a.1.noPositiveFive [3, 4, 5, 6, 7] (by decide +kernel) rfl
  simp [chain, bit0_3_4_5 a, bit7_4_5_6 b, bit0_5_6_7 a] at impossible

private theorem exclude9_14 (p : Points) (a : CoversHole p 9) (b : CoversHole p 14) : False := by
  have impossible := a.1.noPositiveFive [8, 10, 11, 12, 13] (by decide +kernel) rfl
  simp [chain, bit14_8_10_11 b, bit9_10_11_12 a, bit14_11_12_13 b] at impossible

private theorem exclude0_9 (p : Points) (a : CoversHole p 0) (b : CoversHole p 9) : False :=
  Bool.false_ne_true ((bit0_6_7_8 a).symm.trans (bit9_6_7_8 b))

private theorem exclude0_14 (p : Points) (a : CoversHole p 0) (b : CoversHole p 14) : False :=
  Bool.false_ne_true ((bit0_6_7_8 a).symm.trans (bit14_6_7_8 b))

private theorem exclude7_9 (p : Points) (a : CoversHole p 7) (b : CoversHole p 9) : False :=
  Bool.false_ne_true ((bit7_6_7_8 a).symm.trans (bit9_6_7_8 b))

private theorem exclude7_14 (p : Points) (a : CoversHole p 7) (b : CoversHole p 14) : False :=
  Bool.false_ne_true ((bit7_6_7_8 a).symm.trans (bit14_6_7_8 b))

theorem threeFamiliesCannotCover (p q r : Points) :
    ¬ ∀ h : Fin 16, CoversHole p h ∨ CoversHole q h ∨ CoversHole r h := by
  intro cover
  have a := cover 0
  have b := cover 7
  have c := cover 9
  have d := cover 14
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    rcases c with c | c | c <;> rcases d with d | d | d <;>
    first | exact exclude0_7 _ a b | exact exclude0_9 _ a c | exact exclude0_14 _ a d
          | exact exclude7_9 _ b c | exact exclude7_14 _ b d | exact exclude9_14 _ c d

#print axioms threeFamiliesCannotCover
end W140Deletions
