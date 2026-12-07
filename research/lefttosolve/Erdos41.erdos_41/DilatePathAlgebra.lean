module

prelude
public import Init.Grind

@[expose] public section

namespace Erdos41.DilatePathAlgebra

/-- Records the individual integer labels along a directed dilate path. -/
inductive Trace (p q : Int) : Int → List Int → Int → Prop where
  | nil (x : Int) : Trace p q x [] x
  | cons {x y z n : Int} {ns : List Int} :
      p*x = q*y+n → Trace p q y ns z → Trace p q x (n::ns) z

def composite (p q : Int) : List Int → Int
  | [] => 0
  | n::ns => p^ns.length*n + q*composite p q ns

/-- A word of j labels produces an endpoint edge at slope p^j/q^j. -/
theorem endpoint {p q x z : Int} {ns : List Int} (path : Trace p q x ns z) :
    p^ns.length*x = q^ns.length*z+composite p q ns := by
  induction path with
  | nil a => simp [composite]
  | @cons a b c n ns first _ ih =>
    have e₁ := congrArg (fun v : Int => p^ns.length*v) first
    have e₂ := congrArg (fun v : Int => q*v) ih
    simp only [List.length_cons,Int.pow_succ,composite]
    grind

/-- A fixed nonempty return word pins its starting point if the two powers
are unequal. This bounds the exceptional sources with a repeated vertex. -/
theorem fixed_unique {p q x y : Int} {ns : List Int}
    (different : p^ns.length ≠ q^ns.length)
    (px : Trace p q x ns x) (py : Trace p q y ns y) : x=y := by
  have hx := endpoint px
  have hy := endpoint py
  have hz : (p^ns.length-q^ns.length)*(x-y)=0 := by grind
  rcases Int.mul_eq_zero.mp hz with zero | zero
  · exact (different (by omega)).elim
  · omega

end Erdos41.DilatePathAlgebra

#print axioms Erdos41.DilatePathAlgebra.endpoint
#print axioms Erdos41.DilatePathAlgebra.fixed_unique
