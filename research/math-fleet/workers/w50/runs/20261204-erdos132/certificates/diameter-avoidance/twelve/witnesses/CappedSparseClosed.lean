module
prelude
public import CappedSparseRows

public section
namespace Erdos132.CappedSparseRows
open Erdos132.FourCoefficient

structure ClosedLinear (m : Modulus) (q : Linear) : Prop where
  constTerm : Closed m q.c
  xTerm : Closed m q.x
  yTerm : Closed m q.y

structure ClosedQuadratic (m : Modulus) (q : Quadratic) : Prop where
  constTerm : Closed m q.c
  xTerm : Closed m q.x
  yTerm : Closed m q.y
  xxTerm : Closed m q.xx
  xyTerm : Closed m q.xy
  yyTerm : Closed m q.yy

private theorem con_closed {m : Modulus} {a : V} (h : Closed m a) : ClosedLinear m (con a) :=
  ⟨h,constant_closed m 0,constant_closed m 0⟩

private theorem x_closed (m : Modulus) : ClosedLinear m linX :=
  ⟨constant_closed m 0,constant_closed m 1,constant_closed m 0⟩

private theorem y_closed (m : Modulus) : ClosedLinear m linY :=
  ⟨constant_closed m 0,constant_closed m 0,constant_closed m 1⟩

private theorem lzip_closed {m : Modulus} {f : V → V → V}
    (op : ∀ a b, Closed m a → Closed m b → Closed m (f a b))
    {q r : Linear} (hq : ClosedLinear m q) (hr : ClosedLinear m r) :
    ClosedLinear m (lzip f q r) :=
  ⟨op _ _ hq.constTerm hr.constTerm,op _ _ hq.xTerm hr.xTerm,op _ _ hq.yTerm hr.yTerm⟩

private theorem qzip_closed {m : Modulus} {f : V → V → V}
    (op : ∀ a b, Closed m a → Closed m b → Closed m (f a b))
    {q r : Quadratic} (hq : ClosedQuadratic m q) (hr : ClosedQuadratic m r) :
    ClosedQuadratic m (qzip f q r) :=
  ⟨op _ _ hq.constTerm hr.constTerm,op _ _ hq.xTerm hr.xTerm,op _ _ hq.yTerm hr.yTerm,
   op _ _ hq.xxTerm hr.xxTerm,op _ _ hq.xyTerm hr.xyTerm,op _ _ hq.yyTerm hr.yyTerm⟩

private theorem qmap_closed {m : Modulus} (a : V) {q : Quadratic} (h : ClosedQuadratic m q) :
    ClosedQuadratic m (qmap (mul m a) q) :=
  ⟨mul_closed _ _ _ h.constTerm,mul_closed _ _ _ h.xTerm,mul_closed _ _ _ h.yTerm,
   mul_closed _ _ _ h.xxTerm,mul_closed _ _ _ h.xyTerm,mul_closed _ _ _ h.yyTerm⟩

private theorem prod_closed {m : Modulus} (a : Linear) {b : Linear} (h : ClosedLinear m b) :
    ClosedQuadratic m (prod m a b) :=
  ⟨mul_closed _ _ _ h.constTerm,
   add_closed (mul_closed _ _ _ h.constTerm) (mul_closed _ _ _ h.xTerm),
   add_closed (mul_closed _ _ _ h.yTerm) (mul_closed _ _ _ h.constTerm),
   mul_closed _ _ _ h.xTerm,
   add_closed (mul_closed _ _ _ h.yTerm) (mul_closed _ _ _ h.xTerm),
   mul_closed _ _ _ h.yTerm⟩

private theorem old_closed (c : Shape) (k : Nat) : Closed (modulus c) (old c k) := by
  cases c <;> cases k with
  | zero => simp [modulus,old,Closed,constant]
  | succ k => cases k <;> simp [modulus,old,Closed,constant]

private theorem edge_closed (c : Shape) (i j : Nat) : Closed (modulus c) (edge c i j) := by
  let a := min (perm c i) (perm c j)
  let b := max (perm c i) (perm c j)
  change Closed (modulus c) (if a = b then constant 0 else old c ((word c / 8^(a*(13-a)/2+(b-a-1)))%8))
  by_cases eq : a = b
  · rw [if_pos eq]
    exact constant_closed _ _
  · rw [if_neg eq]
    exact old_closed _ _

private theorem star_closed (c : Shape) (w i : Nat) : ClosedLinear (modulus c) (star c w i) := by
  cases c <;> unfold star <;> dsimp only
    <;> split <;> first | exact x_closed _ | exact y_closed _ | exact con_closed (old_closed _ _)

private theorem frame_closed (c : Shape) (w : Nat) :
    ClosedLinear (modulus c) (frame c w).u ∧ ClosedLinear (modulus c) (frame c w).v := by
  have spoke (i : Nat) : ClosedLinear (modulus c)
      (lzip add (con (edge c 0 i)) (lzip sub (star c w 0) (star c w i))) :=
    lzip_closed (fun _ _ ha hb => add_closed ha hb) (con_closed (edge_closed c 0 i))
      (lzip_closed (fun _ _ ha hb => sub_closed ha hb) (star_closed c w 0) (star_closed c w i))
  exact ⟨spoke 1,spoke 2⟩

private theorem norm_closed (c : Shape) (w : Nat) :
    ClosedQuadratic (modulus c) (norm c w (frame c w)) := by
  obtain ⟨u,v⟩ := frame_closed c w
  apply qzip_closed (fun _ _ ha hb => sub_closed ha hb)
  · apply qzip_closed (fun _ _ ha hb => add_closed ha hb)
    · apply qzip_closed (fun _ _ ha hb => sub_closed ha hb)
      · exact qmap_closed _ (prod_closed _ u)
      · exact qmap_closed _ (prod_closed _ v)
    · exact qmap_closed _ (prod_closed _ v)
  · exact qmap_closed _ (prod_closed _ (con_closed (constant_closed _ 1)))

theorem row_closed (c : Shape) (w i : Nat) :
    ClosedQuadratic (modulus c) (row c w i (frame c w)) := by
  unfold row
  split
  · apply prod_closed
    split <;> first | exact con_closed (constant_closed _ 1) | exact x_closed _ | exact y_closed _
  · exact norm_closed c w

theorem target_closed (c : Shape) (i : Nat) :
    ClosedQuadratic (modulus c) (target c i) := by
  unfold target
  split <;> apply prod_closed
  · exact con_closed (constant_closed _ 1)
  · exact con_closed (constant_closed _ 1)
  · exact con_closed (constant_closed _ 1)
  · exact lzip_closed (fun _ _ ha hb => sub_closed ha hb) (y_closed _)
      (con_closed (constant_closed _ 1))

end Erdos132.CappedSparseRows
#print axioms Erdos132.CappedSparseRows.row_closed
#print axioms Erdos132.CappedSparseRows.target_closed
