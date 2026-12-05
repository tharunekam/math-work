/- SPDX-License-Identifier: Apache-2.0 -/
import W19SubdivisionChain

namespace W97PrivateFan

open W19SubdivisionChain
universe u
variable {V : Type u}

def oldBranch {n : Nat} (i : Fin n) : StageVertex n := ⟨i, none⟩

/-- The endpoint occupies the new branch position, with one midpoint per old branch. -/
def fanRow {n : Nat} (y : V) (mid : Fin n → V) : Option (Fin n) → V
  | none => y
  | some i => mid i

private theorem endpoint_misses {n : Nat} (p : StageVertex n) :
    ¬ Incidence (label p) (label (newRow (n := n) none)) := by
  obtain ⟨j, t⟩ := p
  cases t with
  | none => exact id
  | some i =>
    change ¬ (n = i.val ∨ n = j.val)
    have hj := j.isLt
    have hi := i.isLt
    omega

private theorem midpoint_incidence {n : Nat} (p : StageVertex n) (i : Fin n) :
    Incidence (label p) (label (newRow (some i))) ↔ p = oldBranch i := by
  obtain ⟨j, t⟩ := p
  cases t with
  | none =>
    change (j.val = i.val ∨ j.val = n) ↔ (⟨j, none⟩ : StageVertex n) = ⟨i, none⟩
    constructor
    · intro h
      have hj := j.isLt
      have e : j = i := Fin.ext (by omega)
      cases e
      rfl
    · intro h
      exact Or.inl (congrArg (fun v : StageVertex n => v.1.val) h)
  | some k =>
    constructor
    · exact False.elim
    · intro h
      cases h

/-- Assemble a fresh endpoint and its private fan into one induced extension.
Triangle-freeness supplies all nonedges between midpoints sharing y. -/
theorem append_private_fan
    (Adj : V → V → Prop) (symm : ∀ a b, Adj a b → Adj b a)
    (loopless : ∀ a, ¬ Adj a a)
    (triangleFree : ∀ a b c, Adj a b → Adj b c → Adj c a → False)
    (P : Vertex → V → Prop) {n : Nat} (f : StageVertex n → V)
    (good : Good Adj P f)
    (y : V) (mid : Fin n → V) (distinct : Function.Injective mid)
    (freshY : ∀ p, f p ≠ y) (freshMid : ∀ p i, f p ≠ mid i)
    (miss : ∀ p, ¬ Adj (f p) y)
    (center : ∀ i, Adj (f (oldBranch i)) (mid i))
    (toY : ∀ i, Adj (mid i) y)
    (privateTo : ∀ i p, p ≠ oldBranch i → ¬ Adj (f p) (mid i))
    (vertexY : P (label (newRow (n := n) none)) y)
    (vertexMid : ∀ i, P (label (newRow (some i))) (mid i)) :
    Good Adj P (appendRow f (fanRow y mid)) := by
  apply good_append_row Adj symm P f good (fanRow y mid)
  · intro s t h
    cases s with
    | none =>
      cases t with
      | none => rfl
      | some j =>
        change y = mid j at h
        exact (loopless (mid j) (h ▸ toY j)).elim
    | some i =>
      cases t with
      | none =>
        change mid i = y at h
        exact (loopless y (h ▸ toY i)).elim
      | some j => exact congrArg some (distinct h)
  · intro p t
    cases t with
    | none => exact freshY p
    | some i => exact freshMid p i
  · intro p t
    cases t with
    | none =>
      exact ⟨fun h => (miss p h).elim, fun h => (endpoint_misses p h).elim⟩
    | some i =>
      apply Iff.trans _ (midpoint_incidence p i).symm
      constructor
      · intro h
        exact Classical.byContradiction (fun hp => privateTo i p hp h)
      · intro h
        cases h
        exact center i
  · intro s t
    cases s with
    | none =>
      cases t with
      | none => exact ⟨loopless y, False.elim⟩
      | some j => exact ⟨fun _ => Or.inr rfl, fun _ => symm _ _ (toY j)⟩
    | some i =>
      cases t with
      | none => exact ⟨fun _ => Or.inr rfl, fun _ => toY i⟩
      | some j =>
        exact ⟨fun h => triangleFree (mid i) y (mid j)
          (toY i) (symm _ _ (toY j)) (symm _ _ h), False.elim⟩
  · intro t
    cases t with
    | none => exact vertexY
    | some i => exact vertexMid i

/-- Direct adapter for the witness in W19SubdivisionStep.full_extensions.
The old Fin-indexed configuration may include extra vertices. Only coverage
of the labelled stage and alignment of the selected branch centers matter.
Choosing an exclusion set D covering the old stage gives freshness. -/
theorem of_full_extension_witness
    (Adj : V → V → Prop) (symm : ∀ a b, Adj a b → Adj b a)
    (loopless : ∀ a, ¬ Adj a a)
    (triangleFree : ∀ a b c, Adj a b → Adj b c → Adj c a → False)
    (R T D : V → Prop) (inside : ∀ x, T x → R x)
    {m n : Nat} (f : StageVertex n → V) (good : Good Adj (fun _ => R) f)
    (old : Fin m → V) (centers : Fin n → Fin m)
    (recorded : ∀ p, ∃ k, old k = f p)
    (align : ∀ i, old (centers i) = f (oldBranch i))
    (excludeOld : ∀ p, D (f p))
    (y : V) (witness : T y ∧ ¬ D y ∧ (∀ k, ¬ Adj (old k) y) ∧
      ∃ mid : Fin n → V, Function.Injective mid ∧
        ∀ i, R (mid i) ∧ ¬ D (mid i) ∧ Adj (old (centers i)) (mid i) ∧
          Adj (mid i) y ∧ ∀ k, k ≠ centers i → ¬ Adj (old k) (mid i)) :
    ∃ mid : Fin n → V, Good Adj (fun _ => R) (appendRow f (fanRow y mid)) := by
  obtain ⟨hy, outY, miss, mid, inj, facts⟩ := witness
  refine ⟨mid, append_private_fan Adj symm loopless triangleFree _ f good y mid inj
    (fun p eq => outY (eq ▸ excludeOld p))
    (fun p i eq => (facts i).2.1 (eq ▸ excludeOld p)) ?_ ?_
    (fun i => (facts i).2.2.2.1) ?_ (inside y hy) (fun i => (facts i).1)⟩
  · intro p
    obtain ⟨k, hk⟩ := recorded p
    rw [← hk]
    exact miss k
  · intro i
    rw [← align]
    exact (facts i).2.2.1
  · intro i p hp
    obtain ⟨k, hk⟩ := recorded p
    have diff : k ≠ centers i := fun h =>
      hp (good.injective (hk.symm.trans ((congrArg old h).trans (align i))))
    rw [← hk]
    exact (facts i).2.2.2.2 k diff

#print axioms append_private_fan
#print axioms of_full_extension_witness

end W97PrivateFan
