import W51GateRealization

/-! Two synchronously reachable states with different observations suffice
for binary block coding whenever each can return separately to the source.
The return lengths need not agree. Appending the two completed excursions
in opposite orders makes equal-duration based loops. -/
namespace W51.ReturningFork
open W51.FiniteGateGraph

theorem append_left {E : Nat → Nat → Prop} {a b c m n : Nat}
    (u : Walk E a b m) (v : Walk E b c n) (j : Nat) (inside : j≤m) :
    (append u v).vertex j=u.vertex j := by
  by_cases short : j<m
  · change (if j<m then u.vertex j else v.vertex (j-m))=u.vertex j
    rw [if_pos short]
  · have eq : j=m := by omega
    subst j
    change (if m<m then u.vertex m else v.vertex (m-m))=u.vertex m
    rw [if_neg (by omega),Nat.sub_self,v.first,u.last]

theorem from_returns {E : Nat → Nat → Prop} {read : Nat → Bool} {v a b m p q : Nat}
    (u : Walk E v a m) (w : Walk E v b m) (backA : Walk E a v p) (backB : Walk E b v q)
    (different : read a≠read b) :
    ∀ bits : Nat → Bool, ∃ y : Nat → Nat, y 0=v ∧ (∀ t, E (y t) (y (t+1))) ∧
      ∀ j, read (y (j*((m+p)+(m+q))+m))=bits j := by
  have pos : 0<m := by
    by_cases h : m=0
    · subst m
      exact False.elim (different (congrArg read (u.last.symm.trans (u.first.trans (w.first.symm.trans w.last)))))
    · omega
  let left := append u backA
  let right := append w backB
  let ab := append left right
  let ba := append right left
  let ba' : Walk E v v ((m+p)+(m+q)) := {
    vertex := ba.vertex
    first := ba.first
    last := by rw [Nat.add_comm (m+p) (m+q)]; exact ba.last
    step := fun i hi => ba.step i (by omega) }
  have aAt : ab.vertex m=a :=
    (append_left left right m (by omega)).trans ((append_left u backA m (Nat.le_refl _)).trans u.last)
  have bAt : ba'.vertex m=b :=
    (append_left right left m (by omega)).trans ((append_left w backB m (Nat.le_refl _)).trans w.last)
  have diff : read (ab.vertex m)≠read (ba'.vertex m) := by
    rw [aAt,bAt]
    exact different
  exact realize (show m<(m+p)+(m+q) by omega) ab ba' diff

#print axioms append_left
#print axioms from_returns
end W51.ReturningFork
