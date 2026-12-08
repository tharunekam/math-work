module
prelude
public import CappedSparseClosed

public section
namespace Erdos132.CappedSparseRows.PhysicalClosure
open Erdos132.FourCoefficient

theorem con_closed {m : Modulus} {a : V} (h : Closed m a) : ClosedLinear m (con a) :=
  ⟨h,constant_closed m 0,constant_closed m 0⟩

theorem x_closed (m : Modulus) : ClosedLinear m linX :=
  ⟨constant_closed m 0,constant_closed m 1,constant_closed m 0⟩

theorem y_closed (m : Modulus) : ClosedLinear m linY :=
  ⟨constant_closed m 0,constant_closed m 0,constant_closed m 1⟩

theorem lzip_closed {m : Modulus} {f : V → V → V}
    (op : ∀ a b, Closed m a → Closed m b → Closed m (f a b))
    {q r : Linear} (hq : ClosedLinear m q) (hr : ClosedLinear m r) :
    ClosedLinear m (lzip f q r) :=
  ⟨op _ _ hq.constTerm hr.constTerm,op _ _ hq.xTerm hr.xTerm,op _ _ hq.yTerm hr.yTerm⟩

theorem prod_closed {m : Modulus} (a : Linear) {b : Linear} (h : ClosedLinear m b) :
    ClosedQuadratic m (prod m a b) :=
  ⟨mul_closed _ _ _ h.constTerm,
   add_closed (mul_closed _ _ _ h.constTerm) (mul_closed _ _ _ h.xTerm),
   add_closed (mul_closed _ _ _ h.yTerm) (mul_closed _ _ _ h.constTerm),
   mul_closed _ _ _ h.xTerm,
   add_closed (mul_closed _ _ _ h.yTerm) (mul_closed _ _ _ h.xTerm),
   mul_closed _ _ _ h.yTerm⟩

theorem old_closed (c : Shape) (k : Nat) : Closed (modulus c) (old c k) := by
  cases c <;> cases k with
  | zero => simp [modulus,old,Closed,constant]
  | succ k => cases k <;> simp [modulus,old,Closed,constant]

theorem edge_closed (c : Shape) (i j : Nat) : Closed (modulus c) (edge c i j) := by
  let a := min (perm c i) (perm c j)
  let b := max (perm c i) (perm c j)
  change Closed (modulus c) (if a = b then constant 0 else old c ((word c / 8^(a*(13-a)/2+(b-a-1)))%8))
  by_cases eq : a = b
  · rw [if_pos eq]
    exact constant_closed _ _
  · rw [if_neg eq]
    exact old_closed _ _

theorem star_closed (c : Shape) (w i : Nat) : ClosedLinear (modulus c) (star c w i) := by
  cases c <;> unfold star <;> dsimp only
    <;> split <;> first | exact x_closed _ | exact y_closed _ | exact con_closed (old_closed _ _)

theorem frame_closed (c : Shape) (w : Nat) :
    ClosedLinear (modulus c) (frame c w).u ∧ ClosedLinear (modulus c) (frame c w).v := by
  have spoke (i : Nat) : ClosedLinear (modulus c)
      (lzip add (con (edge c 0 i)) (lzip sub (star c w 0) (star c w i))) :=
    lzip_closed (fun _ _ ha hb => add_closed ha hb) (con_closed (edge_closed c 0 i))
      (lzip_closed (fun _ _ ha hb => sub_closed ha hb) (star_closed c w 0) (star_closed c w i))
  exact ⟨spoke 1,spoke 2⟩

theorem linear_add_closed {m : Modulus} {a b : Linear} (ha : ClosedLinear m a) (hb : ClosedLinear m b) :
    ClosedLinear m (lzip add a b) :=
  lzip_closed (fun _ _ x y => add_closed x y) ha hb

theorem linear_sub_closed {m : Modulus} {a b : Linear} (ha : ClosedLinear m a) (hb : ClosedLinear m b) :
    ClosedLinear m (lzip sub a b) :=
  lzip_closed (fun _ _ x y => sub_closed x y) ha hb

end Erdos132.CappedSparseRows.PhysicalClosure
#print axioms Erdos132.CappedSparseRows.PhysicalClosure.frame_closed
