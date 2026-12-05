module
prelude
public import ListTripleBridge
@[expose] public section

namespace Erdos41.IntersectingTripleKernel

/-- Equality of sums determines an unordered list of the stated length. -/
def UniqueAt (P : Nat → Prop) (k : Nat) : Prop :=
  ∀ u v : List Nat, (∀ x, x ∈ u → P x) → (∀ x, x ∈ v → P x) →
    u.length = k → v.length = k → u.sum = v.sum → u.Perm v

/-- Any two equal-sum lists of the stated length have a value in common.
Repetitions are allowed within either list. -/
def IntersectsAt (P : Nat → Prop) (k : Nat) : Prop :=
  ∀ u v : List Nat, (∀ x, x ∈ u → P x) → (∀ x, x ∈ v → P x) →
    u.length = k → v.length = k → u.sum = v.sum → ∃ a, a ∈ u ∧ a ∈ v

private theorem cons_support {P : Nat → Prop} {a : Nat} {l : List Nat}
    (ha : P a) (hl : ∀ x, x ∈ l → P x) : ∀ x, x ∈ a :: l → P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact ha
  · exact hl x h

theorem cancel_common {P : Nat → Prop} {k : Nat}
    (hu : UniqueAt P k) (hi : IntersectsAt P (k+1)) : UniqueAt P (k+1) := by
  intro u v hU hV lu lv hs
  obtain ⟨a, au, av⟩ := hi u v hU hV lu lv hs
  have pu := List.perm_cons_erase au
  have pv := List.perm_cons_erase av
  have su := pu.sum_nat
  have sv := pv.sum_nat
  simp only [List.sum_cons] at su sv
  have e : (u.erase a).Perm (v.erase a) :=
    hu _ _ (fun x hx => hU x (pu.mem_iff.mpr (.tail _ hx)))
      (fun x hx => hV x (pv.mem_iff.mpr (.tail _ hx)))
      (by rw [List.length_erase_of_mem au, lu]; omega)
      (by rw [List.length_erase_of_mem av, lv]; omega) (by omega)
  exact pu.trans ((List.Perm.cons a e).trans pv.symm)

theorem of_successor {P : Nat → Prop} {k : Nat}
    (hs : UniqueAt P (k+1)) : UniqueAt P k := by
  intro u v hu hv lu lv eqSum
  cases u with
  | nil =>
    have z : v.length = 0 := lv.trans lu.symm
    cases v with
    | nil => exact .nil
    | cons b r => simp at z
  | cons a l =>
    have ha : P a := hu a (.head _)
    have p : (a :: a :: l).Perm (a :: v) :=
      hs _ _ (cons_support ha hu) (cons_support ha hv)
        (by rw [List.length_cons, lu]) (by rw [List.length_cons, lv])
        (by simpa only [List.sum_cons] using congrArg (a + ·) eqSum)
    exact p.cons_inv

theorem intersects_of_unique {P : Nat → Prop} {k : Nat}
    (hs : UniqueAt P (k+1)) : IntersectsAt P (k+1) := by
  intro u v hu hv lu lv eqSum
  have p := hs u v hu hv lu lv eqSum
  cases u with
  | nil => simp at lu
  | cons a l => exact ⟨a, .head _, p.mem_iff.mp (.head _)⟩

theorem successor_iff (P : Nat → Prop) (k : Nat) :
    UniqueAt P (k+1) ↔ UniqueAt P k ∧ IntersectsAt P (k+1) :=
  ⟨fun h => ⟨of_successor h, intersects_of_unique h⟩, fun h => cancel_common h.1 h.2⟩

/-- A B₃⁺ subset with unique pair sums is an ordinary B₃ set. -/
theorem triple_iff (P : Nat → Prop) :
    Erdos41.ListTripleBridge.Unique P ↔ UniqueAt P 2 ∧ IntersectsAt P 3 :=
  successor_iff P 2

end Erdos41.IntersectingTripleKernel

#print axioms Erdos41.IntersectingTripleKernel.successor_iff
#print axioms Erdos41.IntersectingTripleKernel.triple_iff
