import FaceHalfKernel
import Init.Data.Nat.Lemmas

namespace VegaFaceHalves
open VegaC00Primitive
noncomputable section

inductive Atom where
  | uniform
  | cycle (mask : Nat)
  | middle (left right : Nat)

def denominator : Atom → Nat
  | .uniform => 26
  | .cycle _ => 10
  | .middle _ _ => 20

def numerator (a : Atom) (i : Nat) : Nat :=
  match a with
  | .uniform => 2
  | .cycle m => choose (bit m i) 2
  | .middle c d => choose (bit c i) 2 + choose (bit d i) 2

def fits (a : Atom) (p : Point) : Bool :=
  both (Nat.beq p.2 (denominator a))
    (both (Nat.beq (2 * tabulateSum 13 (coordinate p)) p.2)
      (every 13 (fun i => Nat.ble (coordinate p i) (numerator a i))))

private theorem split {a b : Bool} (h : both a b=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all [both]

private theorem every_at (n : Nat) (f : Nat → Bool) (h : every n f=true) :
    ∀ i, i<n → f i=true := by
  induction n with
  | zero => intro i hi; exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    obtain ⟨before,last⟩ := split h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · exact ih before i lt
    · simpa only [eq] using last

theorem fit_sound {a : Atom} {p : Point} (h : fits a p=true) :
    p.2=denominator a ∧ 2*tabulateSum 13 (coordinate p)=p.2 ∧
    ∀ i : Fin 13, coordinate p i.val≤numerator a i.val := by
  obtain ⟨den,k⟩ := split h
  obtain ⟨mass,box⟩ := split k
  exact ⟨Nat.eq_of_beq_eq_true den,Nat.eq_of_beq_eq_true mass,
    fun i => Nat.le_of_ble_eq_true (every_at 13 _ box i.val i.isLt)⟩

theorem reverse_pair {p q : Point} (h : checkPair (p,q)=true) : checkPair (q,p)=true := by
  have h' : both (bound p q) (bound q p)=true := h
  obtain ⟨h1,h2⟩ := split h'
  change both (bound q p) (bound p q)=true
  simp only [h1,h2,both]

structure Triangle (a b c : Atom) where
  p0 : Point
  p1 : Point
  p2 : Point
  f0 : fits a p0=true
  f1 : fits b p1=true
  f2 : fits c p2=true
  q00 : checkPair (p0,p0)=true
  q01 : checkPair (p0,p1)=true
  q02 : checkPair (p0,p2)=true
  q11 : checkPair (p1,p1)=true
  q12 : checkPair (p1,p2)=true
  q22 : checkPair (p2,p2)=true

inductive Face (c d : Nat) where
  | direct (triangle : Triangle .uniform (.cycle c) (.cycle d))
  | split (left : Triangle .uniform (.cycle c) (.middle c d))
          (right : Triangle .uniform (.middle c d) (.cycle d))

end
end VegaFaceHalves
#print axioms VegaFaceHalves.fit_sound
