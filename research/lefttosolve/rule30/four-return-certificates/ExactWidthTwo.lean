prelude
import IdleBlock

namespace Rule30ExactWidth

open Rule30Idle
local infixl:65 " ⊻ " => Bool.xor

inductive Choice where
  | zero | left | right

def applyChoice : Choice → Bits 2 → Bits 2
  | .zero => step false false 2
  | .left => step true false 2
  | .right => step false true 2

def schedule : Bool → Bool → Bool → Choice × Choice
  | false, false, false => (.zero, .zero)
  | true, false, false => (.zero, .left)
  | false, true, false => (.left, .left)
  | true, true, false => (.left, .zero)
  | false, false, true => (.right, .left)
  | true, false, true => (.right, .zero)
  | false, true, true => (.left, .right)
  | true, true, true => (.zero, .right)

theorem two_steps (u v s a b : Bool) :
    applyChoice (schedule u v s).2 (applyChoice (schedule u v s).1 (((),a),b)) =
      (((),a ⊻ u), (b ⊻ v) ⊻ (s && a)) := by
  cases u <;> cases v <;> cases s <;> cases a <;> cases b <;> rfl

private theorem bool_affine (f : Bool → Bool) (a b : Bool) :
    (b ⊻ f false) ⊻ ((f false ⊻ f true) && a) = b ⊻ f a := by
  cases a <;> cases b <;> cases hf : f false <;> cases hg : f true <;> rfl

theorem all_width_two (u : Bool) (f : Bool → Bool) :
    ∃ s t : Choice, ∀ a b : Bool,
      applyChoice t (applyChoice s (((),a),b)) = (((),a ⊻ u),b ⊻ f a) := by
  refine ⟨(schedule u (f false) (f false ⊻ f true)).1,
    (schedule u (f false) (f false ⊻ f true)).2,?_⟩
  intro a b
  rw [two_steps,bool_affine]

theorem identity_needs_two (p q : Bool) :
    ¬ ∀ a b : Bool, step p q 2 (((),a),b) = (((),a),b) := by
  intro h
  have h0 := h false false
  have h1 := h true false
  cases p <;> cases q
  · cases h1
  · cases h0
  · cases h0
  · cases h0

theorem all_width_one (u a : Bool) : step u false 1 ((),a) = ((),a ⊻ u) := by
  cases u <;> cases a <;> rfl

#print axioms two_steps
#print axioms all_width_two
#print axioms identity_needs_two
#print axioms all_width_one

end Rule30ExactWidth
