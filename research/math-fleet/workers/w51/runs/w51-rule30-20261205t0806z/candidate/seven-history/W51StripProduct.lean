import W51SevenHistory

/-! A finite check for inclusion of an eastern strip image in a
binary decision diagram. A product state remembers the two most
recent input cells. The final rule step permits both exterior values.
The induction applies to every row accepted by the input diagram. -/
namespace W51.StripProduct
open W51.SevenHistory

structure Diagram where
  child : Nat → Bool → Nat

def tail (bits : Nat → Bool) (i : Nat) : Bool := bits (i+1)

def accepts (d : Diagram) : Nat → Nat → (Nat → Bool) → Prop
  | 0, node, _ => node=1
  | k+1, node, bits => node≠0 ∧ accepts d k (d.child node (bits 0)) (tail bits)

def rule (l x r : Bool) : Bool := xor l (x || r)

def output (boundary : Bool) (bits : Nat → Bool) : Nat → Bool
  | 0 => rule boundary (bits 0) (bits 1)
  | j+1 => rule (bits j) (bits (j+1)) (bits (j+2))

theorem output_tail (left : Bool) (bits : Nat → Bool) :
    tail (output left bits)=output (bits 0) (tail bits) := by
  funext j
  cases j <;> rfl

/-- The count is the number of further input cells after the current
one. At count zero the current rule output still reads the exterior. -/
inductive Inclusion (src dst : Diagram) : Nat → Nat → Nat → Bool → Bool → Prop where
  | last {a b : Nat} {left curr : Bool} :
      (a=1 → b≠0 ∧ ∀ right, dst.child b (rule left curr right)=1) →
      Inclusion src dst 0 a b left curr
  | step {k a b : Nat} {left curr : Bool} :
      (a≠0 → b≠0) →
      (a≠0 → ∀ right, Inclusion src dst k (src.child a right)
        (dst.child b (rule left curr right)) curr right) →
      Inclusion src dst (k+1) a b left curr

theorem product_sound {src dst : Diagram} {k a b : Nat} {left curr : Bool}
    (check : Inclusion src dst k a b left curr) (bits : Nat → Bool)
    (current : bits 0=curr) (before : accepts src k a (tail bits)) :
    accepts dst (k+1) b (output left bits) := by
  induction check generalizing bits with
  | last final =>
    have known := final before
    refine ⟨known.1,?_⟩
    change dst.child _ (rule _ (bits 0) (bits 1))=1
    rw [current]
    exact known.2 (bits 1)
  | @step k a b left curr live descend ih =>
    refine ⟨live before.1,?_⟩
    change accepts dst (k+1) (dst.child b (rule left (bits 0) (bits 1))) (tail (output left bits))
    rw [output_tail,current]
    exact ih before.1 (bits 1) (tail bits) rfl before.2

theorem image_included (src dst : Diagram) (k a b : Nat) (left : Bool)
    (first : ∀ curr, Inclusion src dst k (src.child a curr) b left curr)
    (bits : Nat → Bool) (accepted : accepts src (k+1) a bits) :
    accepts dst (k+1) b (output left bits) :=
  product_sound (first (bits 0)) bits rfl accepted.2

def eastern (s : Nat → Int → Bool) (t j : Nat) : Bool := s t ((j+1 : Nat) : Int)

theorem eastern_step (s : Nat → Int → Bool) (update : Evolves s) (t : Nat) :
    eastern s (t+1)=output (s t 0) (eastern s t) := by
  funext j
  cases j with
  | zero => exact update t 1
  | succ j =>
    change s (t+1) (((j+1)+1 : Nat) : Int)=
      xor (s t ((j+1 : Nat) : Int))
        (s t (((j+1)+1 : Nat) : Int) || s t (((j+2)+1 : Nat) : Int))
    rw [update]
    congr 1
    · congr 1 <;> omega
    · congr 1 <;> congr 1 <;> omega

theorem physical (src dst : Diagram) (k a b : Nat) (s : Nat → Int → Bool)
    (update : Evolves s) (t : Nat)
    (first : ∀ curr, Inclusion src dst k (src.child a curr) b (s t 0) curr)
    (accepted : accepts src (k+1) a (eastern s t)) :
    accepts dst (k+1) b (eastern s (t+1)) := by
  rw [eastern_step s update t]
  exact image_included src dst k a b (s t 0) first _ accepted

#print axioms product_sound
#print axioms image_included
#print axioms eastern_step
#print axioms physical
end W51.StripProduct
