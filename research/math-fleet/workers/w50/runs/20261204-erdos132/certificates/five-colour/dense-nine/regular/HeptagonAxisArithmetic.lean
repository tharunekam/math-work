module
prelude
public import Init.Data.Int.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.Data.Array.Lemmas
public import Init.Omega
public section
namespace Erdos132.HeptagonAxis

structure Coeff where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Inhabited

@[expose] def sub (u v : Coeff) : Coeff := ⟨u.a-v.a,u.b-v.b,u.c-v.c⟩
@[expose] def add (u v : Coeff) : Coeff := ⟨u.a+v.a,u.b+v.b,u.c+v.c⟩

/-- Multiplication in the quotient by X³+X²−2X−1. -/
@[expose] def mul (u v : Coeff) : Coeff :=
  let d3 := u.b*v.c+u.c*v.b
  let d4 := u.c*v.c
  ⟨u.a*v.a+d3-d4, u.a*v.b+u.b*v.a+2*d3-d4,
    u.a*v.c+u.b*v.b+u.c*v.a-d3+3*d4⟩

@[expose] def one : Coeff := ⟨1,0,0⟩
@[expose] def xTerm : Coeff := ⟨0,1,0⟩
@[expose] def xSq : Coeff := ⟨0,0,1⟩
@[expose] def angles (i : Fin 4) : Coeff :=
  #[⟨2,0,0⟩,⟨0,1,0⟩,⟨-2,0,1⟩,⟨1,-1,-1⟩][i.val]!
@[expose] def old (i : Fin 3) : Coeff := angles ⟨i.val+1,by omega⟩

/-- First column of the adjugate of multiplication by u. -/
@[expose] def adj (u : Coeff) : Coeff :=
  let v := mul u xTerm
  let w := mul u xSq
  ⟨v.b*w.c-w.b*v.c,w.b*u.c-u.b*w.c,u.b*v.c-v.b*u.c⟩

@[expose] def residual (i h : Fin 4) (j l : Fin 3) : Coeff :=
  let u := sub (old l) (old j)
  let v := sub (angles h) (angles i)
  add (sub (mul u u) (mul (mul u v) (angles i))) (mul (sub (old j) one) (mul v v))

@[expose] def NonzeroNorm (a : Coeff) : Prop :=
  let p := mul a (adj a)
  p.a≠0 ∧ p.b=0 ∧ p.c=0

instance (a : Coeff) : Decidable (NonzeroNorm a) := by unfold NonzeroNorm; infer_instance

/-- All nontrivial two-chord coincidences on the heptagonal axis have nonzero norm. -/
theorem complete : ∀ (i h : Fin 4) (j l : Fin 3), i<h → j≠l →
    sub (old l) (old j) = sub (angles h) (angles i) ∨ NonzeroNorm (residual i h j l) := by
  decide +kernel

end Erdos132.HeptagonAxis
#print axioms Erdos132.HeptagonAxis.complete
