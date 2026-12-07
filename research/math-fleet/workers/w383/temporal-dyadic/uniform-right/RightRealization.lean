prelude
import TraceBounds

namespace Rule30RightRealization
open Rule30LeftDecoder (tick bit Law)
open Rule30TraceBounds (compatible eastStep advance)

def label (center east : Bool) : Nat := if center then 2 else bit east
def triple (a b c : Bool) : Nat := bit a + 2*bit b + 4*bit c

theorem codes : ∀ b e f g : Bool,
    label b e < 3 ∧ triple e f g < 8 ∧ compatible (label b e) (triple e f g) = true ∧
    (255 : Nat).testBit (triple e f g) = true := by decide

theorem packing : ∀ b e f g h : Bool,
    eastStep (label b e) (triple e f g) h =
      triple (tick b e f) (tick e f g) (tick f g h) := by decide

def eastern (x : Nat → Int → Bool) (t : Nat) (z : Int) : Nat :=
  triple (x t (z+1)) (x t (z+2)) (x t (z+3))

def symbolAt (x : Nat → Int → Bool) (t : Nat) (z : Int) : Nat := label (x t z) (x t (z+1))

def reachable (x : Nat → Int → Bool) (a : Nat) (z : Int) : Nat → Nat
  | 0 => 255
  | n+1 => advance (reachable x a z n) (symbolAt x (a+n) z)

private theorem east_evol (x : Nat → Int → Bool) (law : Law x) (t : Nat) (z : Int) :
    eastern x (t+1) z = eastStep (symbolAt x t z) (eastern x t z) (x t (z+4)) := by
  unfold eastern symbolAt
  rw [law t (z+1), law t (z+2), law t (z+3), show z+1-1=z by omega,
    show z+1+1=z+2 by omega, show z+2-1=z+1 by omega, show z+2+1=z+3 by omega,
    show z+3-1=z+2 by omega, show z+3+1=z+4 by omega]
  exact (packing _ _ _ _ _).symm

/-- Every actual effective word is retained at every time by the same
three-column transition system whose weighted mass is bounded in TraceBounds. -/
theorem included (x : Nat → Int → Bool) (law : Law x) (a : Nat) (z : Int) (n : Nat) :
    reachable x a z n < 256 ∧ (reachable x a z n).testBit (eastern x (a+n) z) = true := by
  induction n with
  | zero =>
    refine ⟨by decide,?_⟩
    exact (codes (x a z) (x a (z+1)) (x a (z+2)) (x a (z+3))).2.2.2
  | succ n ih =>
    let t := a+n
    let S := reachable x a z n
    let q := symbolAt x t z
    let i := eastern x t z
    have facts := codes (x t z) (x t (z+1)) (x t (z+2)) (x t (z+3))
    have sBound : S<256 := ih.1
    have qBound : q<3 := facts.1
    have iBound : i<8 := facts.2.1
    have allowed : compatible q i = true := facts.2.2.1
    have keep := Rule30TraceBounds.successor_contains ⟨S,sBound⟩ ⟨q,qBound⟩ ⟨i,iBound⟩
      (x t (z+4)) ih.2 allowed
    change advance S q < 256 ∧ (advance S q).testBit (eastern x (t+1) z) = true
    rw [east_evol x law]
    refine ⟨?_,keep⟩
    have bounds := (Rule30TraceBounds.finite_bounds ⟨S,sBound⟩).1
    have split : q=0 ∨ q=1 ∨ q=2 := by omega
    rcases split with h | h | h
    · rw [h]; exact bounds.1
    · rw [h]; exact bounds.2.1
    · rw [h]; exact bounds.2.2

end Rule30RightRealization
#print axioms Rule30RightRealization.packing
#print axioms Rule30RightRealization.included
