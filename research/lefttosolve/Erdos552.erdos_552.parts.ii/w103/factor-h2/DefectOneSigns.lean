import Std
namespace Ramsey552.DefectOneSigns

/-- Vertices are numbered 4i+j in the two graphs on sixteen vertices. -/
def rook (a b : Nat) : Bool := a != b && (a/4 == b/4 || a%4 == b%4)

def shrikhande (a b : Nat) : Bool :=
  let x := (b/4 + 4 - a/4)%4
  let y := (b%4 + 4 - a%4)%4
  [(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)].contains (x,y)

def cycle (g : Nat → Nat → Bool) (a b c d : Nat) : Bool :=
  [a,b,c,d].all (· < 16) && [a,b,c,d].eraseDups.length == 4 &&
  g a b && g b c && g c d && g d a

def edgeBit (s : Nat → Nat → Int) (a b : Nat) : Int :=
  s (min a b) (max a b)

def sign (s : Nat → Nat → Int) (a b c d : Nat) : Int :=
  edgeBit s a b + edgeBit s b c + edgeBit s c d + edgeBit s d a

theorem rookNoLift (s : Nat → Nat → Int)
    (h : ∀ a b c d, cycle rook a b c d = true → ∃ z : Int, sign s a b c d = 2*z+1) : False := by
  obtain ⟨z0,h0⟩ : ∃ z : Int, s 0 2 + s 1 2 + s 1 3 + s 0 3 = 2*z+1 := h 0 2 1 3 (by decide)
  obtain ⟨z1,h1⟩ : ∃ z : Int, s 0 1 + s 1 2 + s 2 3 + s 0 3 = 2*z+1 := h 0 1 2 3 (by decide)
  obtain ⟨z2,h2⟩ : ∃ z : Int, s 0 1 + s 1 3 + s 2 3 + s 0 2 = 2*z+1 := h 0 1 3 2 (by decide)
  have oddEven : 2*(s 0 2 + s 1 2 + s 1 3 + s 0 3 + s 0 1 + s 2 3) = 2*(z0 + z1 + z2) + 3 := calc
    _ = (s 0 2 + s 1 2 + s 1 3 + s 0 3) + (s 0 1 + s 1 2 + s 2 3 + s 0 3) + (s 0 1 + s 1 3 + s 2 3 + s 0 2) := by omega
    _ = _ := by rw [h0, h1, h2]; omega
  omega

theorem shrikhandeNoLift (s : Nat → Nat → Int)
    (h : ∀ a b c d, cycle shrikhande a b c d = true → ∃ z : Int, sign s a b c d = 2*z+1) : False := by
  obtain ⟨z0,h0⟩ : ∃ z : Int, s 0 5 + s 1 5 + s 1 12 + s 0 12 = 2*z+1 := h 0 5 1 12 (by decide)
  obtain ⟨z1,h1⟩ : ∃ z : Int, s 0 1 + s 1 2 + s 2 3 + s 0 3 = 2*z+1 := h 0 1 2 3 (by decide)
  obtain ⟨z2,h2⟩ : ∃ z : Int, s 0 1 + s 1 6 + s 5 6 + s 0 5 = 2*z+1 := h 0 1 6 5 (by decide)
  obtain ⟨z3,h3⟩ : ∃ z : Int, s 0 3 + s 3 7 + s 4 7 + s 0 4 = 2*z+1 := h 0 3 7 4 (by decide)
  obtain ⟨z4,h4⟩ : ∃ z : Int, s 0 4 + s 4 8 + s 8 12 + s 0 12 = 2*z+1 := h 0 4 8 12 (by decide)
  obtain ⟨z5,h5⟩ : ∃ z : Int, s 1 6 + s 2 6 + s 2 13 + s 1 13 = 2*z+1 := h 1 6 2 13 (by decide)
  obtain ⟨z6,h6⟩ : ∃ z : Int, s 1 2 + s 2 6 + s 5 6 + s 1 5 = 2*z+1 := h 1 2 6 5 (by decide)
  obtain ⟨z7,h7⟩ : ∃ z : Int, s 1 12 + s 8 12 + s 8 13 + s 1 13 = 2*z+1 := h 1 12 8 13 (by decide)
  obtain ⟨z8,h8⟩ : ∃ z : Int, s 2 3 + s 3 4 + s 4 7 + s 2 7 = 2*z+1 := h 2 3 4 7 (by decide)
  obtain ⟨z9,h9⟩ : ∃ z : Int, s 2 7 + s 7 8 + s 8 13 + s 2 13 = 2*z+1 := h 2 7 8 13 (by decide)
  obtain ⟨z10,h10⟩ : ∃ z : Int, s 3 4 + s 4 8 + s 7 8 + s 3 7 = 2*z+1 := h 3 4 8 7 (by decide)
  have oddEven : 2*(s 0 5 + s 1 5 + s 1 12 + s 0 12 + s 0 1 + s 1 2 + s 2 3 + s 0 3 + s 1 6 + s 5 6 + s 3 7 + s 4 7 + s 0 4 + s 4 8 + s 8 12 + s 2 6 + s 2 13 + s 1 13 + s 8 13 + s 3 4 + s 2 7 + s 7 8) = 2*(z0 + z1 + z2 + z3 + z4 + z5 + z6 + z7 + z8 + z9 + z10) + 11 := calc
    _ = (s 0 5 + s 1 5 + s 1 12 + s 0 12) + (s 0 1 + s 1 2 + s 2 3 + s 0 3) + (s 0 1 + s 1 6 + s 5 6 + s 0 5) + (s 0 3 + s 3 7 + s 4 7 + s 0 4) + (s 0 4 + s 4 8 + s 8 12 + s 0 12) + (s 1 6 + s 2 6 + s 2 13 + s 1 13) + (s 1 2 + s 2 6 + s 5 6 + s 1 5) + (s 1 12 + s 8 12 + s 8 13 + s 1 13) + (s 2 3 + s 3 4 + s 4 7 + s 2 7) + (s 2 7 + s 7 8 + s 8 13 + s 2 13) + (s 3 4 + s 4 8 + s 7 8 + s 3 7) := by omega
    _ = _ := by rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; omega
  omega

#print axioms rookNoLift
#print axioms shrikhandeNoLift
end Ramsey552.DefectOneSigns
