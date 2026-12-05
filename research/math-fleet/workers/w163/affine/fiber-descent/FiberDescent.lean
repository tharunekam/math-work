prelude
import Init.Data.Bool

namespace W163.FiberDescent

def tri (a b c : Bool) : Bool := a ^^ (b ^^ c)

def switched {α : Type} (g : α → α → Bool) (p : α → Bool)
    (x y : α) : Bool := (g x y ^^ p x) ^^ p y

theorem triangle_solve (a b c : Bool) (h : tri a b c = false) :
    (c ^^ a) = b := by
  unfold tri at h
  cases a <;> cases b <;> cases c <;> simp_all

theorem left_bits (a b c p : Bool) (h : tri a b c = false) :
    (c ^^ a) ^^ p = (b ^^ false) ^^ p := by
  rw [triangle_solve a b c h]
  cases b <;> rfl

theorem switch_symm {α : Type} (g : α → α → Bool)
    (p : α → Bool) (hs : ∀ x y, g x y = g y x) (x y : α) :
    switched g p x y = switched g p y x := by
  unfold switched
  rw [hs x y]
  generalize g y x = a
  generalize p x = b
  generalize p y = c
  cases a <;> cases b <;> cases c <;> rfl

/-- If triangles with two vertices in the same fiber have zero sign, a
    canonical vertex switch makes every edge constant on its fiber pair.
    This is an exact graph lemma; the linear quotient extension is separate. -/
theorem fiber_switch_normal_form {α β : Type} (g : α → α → Bool)
    (π : α → β) (r : β → α) (hr : ∀ i, π (r i) = i)
    (hd : ∀ x, g x x = false) (hs : ∀ x y, g x y = g y x)
    (hz : ∀ x y z, π x = π y → tri (g x y) (g y z) (g x z) = false)
    (x y : α) :
    switched g (fun z => g z (r (π z))) x y =
      g (r (π x)) (r (π y)) := by
  let p : α → Bool := fun z => g z (r (π z))
  change switched g p x y = _
  have hp : ∀ i, p (r i) = false := by
    intro i
    change g (r i) (r (π (r i))) = false
    rw [hr i]
    exact hd (r i)
  have hl : ∀ u v, switched g p u v = switched g p (r (π u)) v := by
    intro u v
    have ht := hz u (r (π u)) v (hr (π u)).symm
    unfold switched
    rw [hp]
    change (g u v ^^ g u (r (π u))) ^^ p v =
      (g (r (π u)) v ^^ false) ^^ p v
    exact left_bits _ _ _ _ ht
  calc
    switched g p x y = switched g p (r (π x)) y := hl x y
    _ = switched g p y (r (π x)) := switch_symm g p hs _ _
    _ = switched g p (r (π y)) (r (π x)) := hl y _
    _ = switched g p (r (π x)) (r (π y)) := switch_symm g p hs _ _
    _ = g (r (π x)) (r (π y)) := by
      unfold switched
      rw [hp, hp]
      cases g (r (π x)) (r (π y)) <;> rfl

/-- The two displayed cocycle identities are the Boolean algebra behind
    the extension of a direction primitive from H to H + <e>. -/
theorem mixed_cocycle (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
    d = a ^^ (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem mixed_extension (hu hv huv cuv ceu cev ceuv : Bool)
    (h : cuv = tri hu hv huv) :
    tri hu (hv ^^ cev) (huv ^^ ceuv) = cuv ^^ (cev ^^ ceuv) := by
  subst cuv
  unfold tri
  decide +revert

theorem two_shift_extension (hu hv huv ceu cev : Bool) :
    tri (hu ^^ ceu) (hv ^^ cev) huv = tri hu hv huv ^^ (ceu ^^ cev) := by
  unfold tri
  decide +revert

#print axioms triangle_solve
#print axioms left_bits
#print axioms switch_symm
#print axioms fiber_switch_normal_form
#print axioms mixed_cocycle
#print axioms mixed_extension
#print axioms two_shift_extension

end W163.FiberDescent
