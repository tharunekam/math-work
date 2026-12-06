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

theorem offsetParity (a b c d : Bool)
    (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- Offsets between two functions whose pair derivatives agree are constant.
theorem derivativeOffset {V : Type} (p q : V → Bool) (o : V)
    (h : ∀ x y, (p x ^^ p y) = (q x ^^ q y)) :
    ∀ x, (p x ^^ q x) = (p o ^^ q o) := by
  intro x
  exact offsetParity (p x) (p o) (q x) (q o) (h x o)

-- The derivative cocycle is trivialized by switching separately on each orbit.
theorem orbitSwitch {H : Type} (add : H → H → H) (r : H) (p : H → H → Bool)
    (cocycle : ∀ k l x, p (add k l) x = (p k x ^^ p l (add x k))) :
    ∀ u k, p (add u k) r = (p u r ^^ p k (add r u)) := by
  intro u k
  exact cocycle u k r

theorem normalizedProfile (p a b t : Bool)
    (h : ((p ^^ a) ^^ b) = t) : (a ^^ b) = (t ^^ p) := by
  cases p <;> cases a <;> cases b <;> cases t <;> simp_all

-- Common old triangle signs make the horizontal/vertical normalized profiles
-- equal after adding the intra-fiber character p ^^ q.
theorem normalizedProfiles (p q a0 a1 b0 b1 t : Bool)
    (hA : ((p ^^ a0) ^^ a1) = t)
    (hB : ((q ^^ b0) ^^ b1) = t) :
    ((a0 ^^ a1) ^^ (p ^^ q)) = (b0 ^^ b1) := by
  rw [normalizedProfile p a0 a1 t hA, normalizedProfile q b0 b1 t hB]
  cases p <;> cases q <;> cases t <;> decide

#print axioms cutUnique
#print axioms potentialDescent
#print axioms characterAdd
#print axioms profileAgree
#print axioms derivativeOffset
#print axioms orbitSwitch
#print axioms normalizedProfiles

end W163.PeriodicGrid
