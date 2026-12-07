module
prelude
public import ListTripleBridge
public import Init.Data.Int.Lemmas

@[expose] public section
namespace Erdos41.CarryColoredCycles
open ListTripleBridge

structure Edge (P : Nat → Prop) (left right : Nat → Nat)
    (l r : Nat → Int) (carry : Int) (u v : Nat) where
  val : Nat
  inside : P val
  first : left val=u
  second : right val=v
  balance : (val : Int)+carry=l u+r v

private theorem covered {P : Nat → Prop} {x y z : Nat}
    (hx : P x) (hy : P y) (hz : P z) : ∀ a∈[x,y,z],P a := by
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz

/-- A constant-carry CRT class of actual B₃ sites cannot contain a simple square. -/
theorem no_four {P : Nat → Prop} {left right : Nat → Nat} {l r : Nat → Int}
    {carry : Int} {u v s t : Nat} (old : Unique P) (uv : u≠v) (st : s≠t)
    (a : Edge P left right l r carry u s) (b : Edge P left right l r carry v t)
    (c : Edge P left right l r carry v s) (d : Edge P left right l r carry u t) : False := by
  have sum : a.val+b.val=c.val+d.val := by
    have := a.balance
    have := b.balance
    have := c.balance
    have := d.balance
    omega
  have perm := old [a.val,a.val,b.val] [a.val,c.val,d.val]
    (covered a.inside a.inside b.inside) (covered a.inside c.inside d.inside)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have mem := perm.cons_inv.mem_iff.mp (show a.val∈[a.val,b.val] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with x|x
  · exact uv (a.first.symm.trans ((congrArg left x).trans c.first))
  · exact st (a.second.symm.trans ((congrArg right x).trans d.second))

/-- A constant-carry CRT class of actual B₃ sites cannot contain a simple six-cycle. -/
theorem no_six {P : Nat → Prop} {left right : Nat → Nat} {l r : Nat → Int}
    {carry : Int} {u v w s t z : Nat} (old : Unique P)
    (uv : u≠v) (uw : u≠w) (sz : s≠z)
    (a : Edge P left right l r carry u s) (b : Edge P left right l r carry v t)
    (c : Edge P left right l r carry w z) (d : Edge P left right l r carry v s)
    (e : Edge P left right l r carry w t) (f : Edge P left right l r carry u z) : False := by
  have sum : a.val+b.val+c.val=d.val+e.val+f.val := by
    have := a.balance
    have := b.balance
    have := c.balance
    have := d.balance
    have := e.balance
    have := f.balance
    omega
  have perm := old [a.val,b.val,c.val] [d.val,e.val,f.val]
    (covered a.inside b.inside c.inside) (covered d.inside e.inside f.inside)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have mem := perm.mem_iff.mp (show a.val∈[a.val,b.val,c.val] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with x|x|x
  · exact uv (a.first.symm.trans ((congrArg left x).trans d.first))
  · exact uw (a.first.symm.trans ((congrArg left x).trans e.first))
  · exact sz (a.second.symm.trans ((congrArg right x).trans f.second))

end Erdos41.CarryColoredCycles
#print axioms Erdos41.CarryColoredCycles.no_four
#print axioms Erdos41.CarryColoredCycles.no_six
