module
prelude
public import Init
public section
namespace Erdos132.FourCoefficient

structure V where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr, Inhabited

instance : BEq V := ⟨fun a b => decide (a=b)⟩

instance : LawfulBEq V where
  eq_of_beq := by
    intro a b h
    exact of_decide_eq_true (show decide (a=b)=true from h)
  rfl := by
    intro a
    exact decide_eq_true (show a=a from Eq.refl a)

inductive Modulus where
  | linear (p : Int)
  | quadratic (p q : Int)
  | cubic (p q r : Int)
  | quartic (p q r s : Int)
deriving DecidableEq, BEq, Repr

@[expose] def constant (z : Int) : V := ⟨z,0,0,0⟩
@[expose] def add (u v : V) : V := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
@[expose] def sub (u v : V) : V := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d⟩
@[expose] def scale (n : Int) (v : V) : V := ⟨n*v.a,n*v.b,n*v.c,n*v.d⟩

@[expose] def Closed : Modulus → V → Prop
  | .linear _, v => v.b=0 ∧ v.c=0 ∧ v.d=0
  | .quadratic _ _, v => v.c=0 ∧ v.d=0
  | .cubic _ _ _, v => v.d=0
  | .quartic _ _ _ _, _ => True

/-- Multiplication by the distinguished root, with the highest coefficient reduced
using its monic equation. -/
@[expose] def step : Modulus → V → V
  | .linear p, v => ⟨-p*v.a,0,0,0⟩
  | .quadratic p q, v => ⟨-p*v.b,v.a-q*v.b,0,0⟩
  | .cubic p q r, v => ⟨-p*v.c,v.a-q*v.c,v.b-r*v.c,0⟩
  | .quartic p q r s, v => ⟨-p*v.d,v.a-q*v.d,v.b-r*v.d,v.c-s*v.d⟩

@[expose] def mul (m : Modulus) (u v : V) : V :=
  let t := step m v
  let tt := step m t
  add (add (scale u.a v) (scale u.b t)) (add (scale u.c tt) (scale u.d (step m tt)))

theorem step_closed (m : Modulus) (v : V) : Closed m (step m v) := by
  cases m <;> simp [step,Closed]

theorem constant_closed (m : Modulus) (n : Int) : Closed m (constant n) := by
  cases m <;> simp [constant,Closed]

theorem scale_closed {m : Modulus} {v : V} (h : Closed m v) (z : Int) :
    Closed m (scale z v) := by
  cases m <;> simp_all [Closed,scale]

theorem add_closed {m : Modulus} {u v : V} (h : Closed m u) (k : Closed m v) :
    Closed m (add u v) := by
  cases m <;> simp_all [Closed,add]

theorem sub_closed {m : Modulus} {u v : V} (h : Closed m u) (k : Closed m v) :
    Closed m (sub u v) := by
  cases m <;> simp_all [Closed,sub]

theorem mul_closed (m : Modulus) (u v : V) (hv : Closed m v) : Closed m (mul m u v) :=
  add_closed (add_closed (scale_closed hv _) (scale_closed (step_closed _ _) _))
    (add_closed (scale_closed (step_closed _ _) _) (scale_closed (step_closed _ _) _))

end Erdos132.FourCoefficient
#print axioms Erdos132.FourCoefficient.mul_closed
