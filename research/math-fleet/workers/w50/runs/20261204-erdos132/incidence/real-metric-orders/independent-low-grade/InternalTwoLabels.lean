import Init

namespace Erdos132.InternalTwoLabels

def level : Bool → Int
  | false => 1
  | true => 3

def gram (i j k l m n : Bool) : Int :=
  let a := 2*level i
  let b := 2*level j
  let c := 2*level k
  let u := level i+level j-level l
  let v := level i+level k-level m
  let w := level j+level k-level n
  a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- All ten bits are genuine squared lengths of distinct sites. The
five planar Gram equations cannot hold simultaneously. -/
theorem no_five_patterns : ∀ a b c d e f g h i j : Bool,
    gram a b c e f h=0 → gram a b d e g i=0 →
    gram a c d f g j=0 → gram b c d h i j=0 →
    gram e f g h i j=0 → False := by decide

/-- A feasible four-site word has one long edge or a long triangle. -/
theorem four_patterns : ∀ a b c d e f : Bool, gram a b c d e f=0 →
    a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat=1 ∨
    (a=true ∧ b=true ∧ d=true) ∨ (a=true ∧ c=true ∧ e=true) ∨
    (b=true ∧ c=true ∧ f=true) ∨ (d=true ∧ e=true ∧ f=true) := by decide

#print axioms no_five_patterns
#print axioms four_patterns
end Erdos132.InternalTwoLabels
