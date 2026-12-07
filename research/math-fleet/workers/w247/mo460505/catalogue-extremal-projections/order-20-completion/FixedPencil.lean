prelude
import Init.Data.Bool
import Init.Tactics

namespace W247.FixedPencil

def rect22 (a b u v : Bool) : Bool :=
  (a ^^ u) ^^ (a ^^ v) ^^ (b ^^ u) ^^ (b ^^ v)

def rect23 (a b u v w : Bool) : Bool :=
  (a ^^ u) ^^ (a ^^ v) ^^ (a ^^ w) ^^
  (b ^^ u) ^^ (b ^^ v) ^^ (b ^^ w)

theorem even_rectangle (a b u v : Bool) : rect22 a b u v = false := by
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

theorem odd_rectangle (a b u v w : Bool) : rect23 a b u v w = (a ^^ b) := by
  cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> rfl

theorem short_coset (d h : Bool) : (d ^^ (d ^^ h)) = h := by
  cases d <;> cases h <;> rfl

#print axioms even_rectangle
#print axioms odd_rectangle
#print axioms short_coset
end W247.FixedPencil
