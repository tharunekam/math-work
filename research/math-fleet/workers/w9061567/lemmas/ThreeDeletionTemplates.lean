import Mathlib

namespace Erdos107Deletion

abbrev Coloring := ℕ → ℕ → ℕ → Bool
abbrev Pin := ℕ × ℕ × ℕ × Bool

def pins : List Pin :=
  [(6,7,8,true), (7,8,9,true), (5,6,7,false), (8,9,10,false),
   (2,3,4,false), (11,12,13,true), (7,8,10,false), (4,5,6,true)]

def rankAfter (omitted x : ℕ) : ℕ := if omitted < x then x-1 else x

/-- The surviving signs refer to ranks in the same ordered 15-point template. -/
def pinOK (g : Coloring) (omitted : ℕ) (p : Pin) : Bool :=
  let (a,b,c,t) := p
  a == omitted || b == omitted || c == omitted ||
    (g (rankAfter omitted a) (rankAfter omitted b) (rankAfter omitted c) == t)

def Supports (g : Coloring) (omitted : ℕ) : Prop :=
  pins.all (pinOK g omitted) = true

theorem incompatible (g : Coloring) :
    (¬ (Supports g 0 ∧ Supports g 7)) ∧
    (¬ (Supports g 0 ∧ Supports g 10)) ∧
    (¬ (Supports g 7 ∧ Supports g 10)) := by
  have h0 (h : Supports g 0) : g 4 5 6 = false := by
    have h' := List.all_eq_true.mp h (5,6,7,false) (by decide)
    simpa [pinOK, rankAfter] using h'
  have h7a (h : Supports g 7) : g 4 5 6 = true := by
    have h' := List.all_eq_true.mp h (4,5,6,true) (by decide)
    simpa [pinOK, rankAfter] using h'
  have h10a (h : Supports g 10) : g 4 5 6 = true := by
    have h' := List.all_eq_true.mp h (4,5,6,true) (by decide)
    simpa [pinOK, rankAfter] using h'
  have h7b (h : Supports g 7) : g 7 8 9 = false := by
    have h' := List.all_eq_true.mp h (8,9,10,false) (by decide)
    simpa [pinOK, rankAfter] using h'
  have h10b (h : Supports g 10) : g 7 8 9 = true := by
    have h' := List.all_eq_true.mp h (7,8,9,true) (by decide)
    simpa [pinOK, rankAfter] using h'
  constructor
  · rintro ⟨x,y⟩
    simpa [h0 x] using h7a y
  constructor
  · rintro ⟨x,y⟩
    simpa [h0 x] using h10a y
  · rintro ⟨x,y⟩
    simpa [h7b x] using h10b y

/-- Even arbitrary Boolean templates cannot cover these three deletions with two colorings. -/
theorem two_do_not_cover (f g : Coloring) :
    ¬ ((Supports f 0 ∨ Supports g 0) ∧ (Supports f 7 ∨ Supports g 7) ∧
      (Supports f 10 ∨ Supports g 10)) := by
  have hf := incompatible f
  have hg := incompatible g
  rintro ⟨a,b,c⟩
  rcases a with a | a
  · rcases b with b | b
    · exact hf.1 ⟨a,b⟩
    · rcases c with c | c
      · exact hf.2.1 ⟨a,c⟩
      · exact hg.2.2 ⟨b,c⟩
  · rcases b with b | b
    · rcases c with c | c
      · exact hf.2.2 ⟨b,c⟩
      · exact hg.2.1 ⟨a,c⟩
    · exact hg.1 ⟨a,b⟩

def orientation (y : Array ℤ) (i j k : ℕ) : Bool :=
  decide (((j : ℤ) - i) * (y.getD k 0 - y.getD i 0) >
    ((k : ℤ) - i) * (y.getD j 0 - y.getD i 0))

def first : Array ℤ := #[-21,-9,-9,-10,-12,22,18,15,13,-1,-4,-8,-8,-12,-15]
def second : Array ℤ := #[25,25,26,28,-27,-17,-6,-2,8,17,4,1,15,20,24]
def third : Array ℤ := #[4,5,5,9,9,10,25,27,30,34,4,-27,-34,6,6]

def covered (y : Array ℤ) : List ℕ :=
  (List.range 16).filter fun d => pins.all (pinOK (orientation y) d)

theorem first_coverage : covered first = [0,1,2,3,4,5,6] := by decide +kernel
theorem second_coverage : covered second = [7,8,9] := by decide +kernel
theorem third_coverage : covered third = [8,10,11,12,13,14,15] := by decide +kernel

theorem three_cover (d : Fin 16) :
    Supports (orientation first) d ∨ Supports (orientation second) d ∨
      Supports (orientation third) d := by
  unfold Supports
  fin_cases d <;> decide +kernel

#print axioms two_do_not_cover
#print axioms three_cover

end Erdos107Deletion
