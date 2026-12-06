import Lean

namespace W163.PeriodicGrid

-- A Boolean cut has a unique potential once its value at one vertex is fixed.
theorem xorCancelRight (a b c : Bool) (h : (a ^^ c) = (b ^^ c)) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem cutUnique {V : Type} (p q : V → Bool) (o : V)
    (h : ∀ x y, (p x ^^ p y) = (q x ^^ q y)) (h0 : p o = q o) :
    ∀ x, p x = q x := by
  intro x
  have hx := h x o
  rw [h0] at hx
  exact xorCancelRight (p x) (q x) (q o) hx

-- Equivariant potentials descend to a common-fiber coordinate.
theorem potentialDescent {H I J : Type} (add : H → H → H) (zero : H)
    (zero_add : ∀ u, add zero u = u)
    (cancel : ∀ u v, add (add u v) u = v)
    (p : I → H → J → H → Bool) (chi : H → Bool)
    (equiv : ∀ i u j v k, p i (add u k) j (add v k) = (p i u j v ^^ chi k)) :
    ∀ i u j v, p i u j v = (p i zero j (add u v) ^^ chi u) := by
  intro i u j v
  simpa only [zero_add, cancel] using equiv i zero j (add u v) u

theorem xorCancelAssoc (a b c d : Bool)
    (h : (a ^^ b) = ((a ^^ c) ^^ d)) : b = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- The common derivative of an equivariant potential is additive.
theorem characterAdd {H : Type} (add : H → H → H) (o : H)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (p c : H → Bool)
    (h : ∀ x k, p (add x k) = (p x ^^ c k)) :
    ∀ k l, c (add k l) = (c k ^^ c l) := by
  intro k l
  have hx := h (add o k) l
  rw [assoc, h o (add k l), h o k] at hx
  exact xorCancelAssoc (p o) (c (add k l)) (c k) (c l) hx

theorem profileAgree (p q c d : Bool)
    (h : ((p ^^ c) ^^ d) = ((q ^^ c) ^^ d)) : p = q := by
  exact xorCancelRight p q c (xorCancelRight (p ^^ c) (q ^^ c) d h)

-- Offsets between two functions whose pair derivatives agree are constant.
theorem derivativeOffset {V : Type} (p q : V → Bool) (o : V)
    (h : ∀ x y, (p x ^^ p y) = (q x ^^ q y)) :
    ∀ x, (p x ^^ q x) = (p o ^^ q o) := by
  intro x
  have hx := h x o
  generalize hpx : p x = a at hx ⊢
  generalize hpo : p o = b at hx ⊢
  generalize hqx : q x = c at hx ⊢
  generalize hqo : q o = d at hx ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

#print axioms cutUnique
#print axioms potentialDescent
#print axioms characterAdd
#print axioms profileAgree
#print axioms derivativeOffset

end W163.PeriodicGrid
