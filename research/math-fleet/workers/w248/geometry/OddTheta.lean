import Init

/-! Exact integer matrix identities for the odd-level theta marking, and
the signed terminal comparison from the local incidence and expansion counts. -/

namespace CayleyGrowth.OddTheta

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

private def mul (x y : Mat) : Mat :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

private def neg (x : Mat) : Mat := ⟨-x.a,-x.b,-x.c,-x.d⟩
private def ident : Mat := ⟨1,0,0,1⟩
private def sm : Mat := ⟨0,-1,1,0⟩
private def tm : Mat := ⟨1,1,0,1⟩
private def ti : Mat := ⟨1,-1,0,1⟩
private def u : Mat := mul tm tm
private def ui : Mat := mul ti ti
private def r : Mat := mul sm tm

inductive Row | zero | one | two
inductive Move | rot | pos | negT

private def rep : Row → Mat
  | .zero => ident | .one => r | .two => mul r r

private def step : Move → Mat
  | .rot => sm | .pos => tm | .negT => ti

private def dest : Row → Move → Row
  | .zero,.rot => .zero | .zero,_ => .one
  | .one,.rot => .two | .one,_ => .zero
  | .two,.rot => .one | .two,_ => .two

private def correction : Row → Move → Mat
  | .zero,.rot | .zero,.pos | .one,.negT => sm
  | .one,.rot | .one,.pos | .two,.negT => mul sm u
  | .zero,.negT | .two,.rot | .two,.pos => mul ui sm

theorem schreier_table (i : Row) (a : Move) :
    mul (rep i) (step a) = mul (correction i a) (rep (dest i a)) ∨
    mul (rep i) (step a) = neg (mul (correction i a) (rep (dest i a))) := by
  cases i <;> cases a <;> decide

private def bit (b : Bool) : Nat := if b then 1 else 0

theorem midpoint (left right : Bool) :
    bit (left != right) ≤ bit left+bit right ∧
    bit (left != right)+bit left+bit right ≤ 2 := by
  cases left <;> cases right <;> decide

theorem two_step_exit {f p et upward low middle high prev v : Nat}
    (sum : 2*v = low+middle+high) (lower : low ≤ 2*et)
    (higher : high ≤ upward) (atPrev : middle+prev ≤ 2*p)
    (incidence : prev+2*et+upward = 2*f) :
    v+f ≤ p+2*et+upward := by omega

theorem degree_comparison {f p et upS upT sExit v : Nat}
    (rotation : sExit+2*f ≤ 2*p+2*et+upS+upT)
    (trans : v+f ≤ p+2*et+upT)
    (expansion : 997*f ≤ 20000*(3*sExit+2*v)) :
    160997*f ≤ 160000*p+200000*et+60000*upS+100000*upT := by omega

theorem signed_large {f p e q u0 h : Nat}
    (large : 4000 ≤ f) (last : f ≤ 2*q+4) (prev : 2*u0 ≤ p+8)
    (lift : 2*h ≤ e) (few : 4000*e ≤ f)
    (projective : 160997*q ≤ 160000*u0+200000*h) :
    4000*f ≤ 3999*p := by omega

theorem signed_small {f p : Nat} (small : f<4000) (strict : f<p) :
    4000*f ≤ 3999*p := by omega

end CayleyGrowth.OddTheta

#print axioms CayleyGrowth.OddTheta.schreier_table
#print axioms CayleyGrowth.OddTheta.midpoint
#print axioms CayleyGrowth.OddTheta.two_step_exit
#print axioms CayleyGrowth.OddTheta.degree_comparison
#print axioms CayleyGrowth.OddTheta.signed_large
#print axioms CayleyGrowth.OddTheta.signed_small
