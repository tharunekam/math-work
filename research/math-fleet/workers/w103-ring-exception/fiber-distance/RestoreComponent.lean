import Std

namespace Ramsey552.RestoreComponent

/-- Reachability by a finite edge path, with paths of length zero allowed. -/
inductive Walk {V : Type} (E : V → V → Prop) : V → V → Prop where
  | refl (v : V) : Walk E v v
  | tail {a b c : V} : Walk E a b → E b c → Walk E a c

private theorem append {V : Type} {E : V → V → Prop} {x y z : V}
    (h : Walk E x y) (k : Walk E y z) : Walk E x z := by
  induction k with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

private theorem reverse {V : Type} {E : V → V → Prop}
    (symm : ∀ u v, E u v → E v u) {x y : V} (h : Walk E x y) : Walk E y x := by
  induction h with
  | refl => exact .refl _
  | tail h e ih => exact append (.tail (.refl _) (symm _ _ e)) ih

/-- Restoring exactly one vertex. none is adjacent to its specified links;
all old adjacency is preserved on some vertices. -/
def Added {V : Type} (E : V → V → Prop) (links : V → Prop) : Option V → Option V → Prop
  | none, none => False
  | none, some x => links x
  | some x, none => links x
  | some x, some y => E x y

def Touched {V : Type} (E : V → V → Prop) (links : V → Prop) (x : V) : Prop :=
  ∃ u, links u ∧ Walk E u x

/-- Explicit description of the restored component partition. -/
def Merged {V : Type} (E : V → V → Prop) (links : V → Prop) : Option V → Option V → Prop
  | none, none => True
  | none, some y => Touched E links y
  | some x, none => Touched E links x
  | some x, some y => Walk E x y ∨ Touched E links x ∧ Touched E links y

private theorem extendTouched {V : Type} {E : V → V → Prop} {l : V → Prop} {x y : V}
    (hx : Touched E l x) (path : Walk E x y) : Touched E l y := by
  obtain ⟨u, hu, h⟩ := hx
  exact ⟨u,hu,append h path⟩

private theorem transMerged {V : Type} {E : V → V → Prop} {l : V → Prop}
    (symm : ∀ u v, E u v → E v u) {x y z : Option V}
    (h : Merged E l x y) (k : Merged E l y z) : Merged E l x z := by
  cases x <;> cases y <;> cases z
  · trivial
  · exact k
  · trivial
  · rcases k with ky | ⟨_,kz⟩
    · exact extendTouched h ky
    · exact kz
  · exact h
  · exact Or.inr ⟨h,k⟩
  · rcases h with hxy | ⟨hx,_⟩
    · exact extendTouched k (reverse symm hxy)
    · exact hx
  · rcases h with hxy | ⟨hx,hy⟩
    · rcases k with kyz | ⟨ky,kz⟩
      · exact Or.inl (append hxy kyz)
      · exact Or.inr ⟨extendTouched ky (reverse symm hxy),kz⟩
    · rcases k with kyz | ⟨_,kz⟩
      · exact Or.inr ⟨hx,extendTouched hy kyz⟩
      · exact Or.inr ⟨hx,kz⟩

private theorem edgeMerged {V : Type} {E : V → V → Prop} {l : V → Prop} {x y : Option V}
    (e : Added E l x y) : Merged E l x y := by
  cases x <;> cases y
  · trivial
  · exact ⟨_,e,.refl _⟩
  · exact ⟨_,e,.refl _⟩
  · exact Or.inl (.tail (.refl _) e)

private theorem liftWalk {V : Type} {E : V → V → Prop} {l : V → Prop} {x y : V}
    (w : Walk E x y) : Walk (Added E l) (some x) (some y) := by
  induction w with
  | refl => exact .refl _
  | tail _ e ih => exact .tail ih e

private theorem fromNew {V : Type} {E : V → V → Prop} {l : V → Prop} {x : V}
    (h : Touched E l x) : Walk (Added E l) none (some x) := by
  obtain ⟨v,hv,p⟩ := h
  exact append (show Walk (Added E l) none (some v) from .tail (.refl _) hv) (liftWalk p)

private theorem symmetricAdded {V : Type} {E : V → V → Prop} {l : V → Prop}
    (symm : ∀ u v, E u v → E v u) : ∀ x y, Added E l x y → Added E l y x := by
  intro x y e
  cases x <;> cases y
  · exact e
  · exact e
  · exact e
  · exact symm _ _ e

/-- The restored vertex joins exactly the old components containing one of
its neighbors. All other old components retain their vertex sets. -/
theorem restoredReachability {V : Type} {E : V → V → Prop} {l : V → Prop}
    (symm : ∀ u v, E u v → E v u) (x y : Option V) :
    Walk (Added E l) x y ↔ Merged E l x y := by
  constructor
  · intro w
    induction w with
    | refl => cases x <;> first | trivial | exact Or.inl (.refl _)
    | tail _ e ih => exact transMerged symm ih (edgeMerged e)
  · intro h
    cases x <;> cases y
    · exact .refl _
    · exact fromNew h
    · exact reverse (symmetricAdded symm) (fromNew h)
    · rcases h with w | ⟨hx,hy⟩
      · exact liftWalk w
      · exact append (reverse (symmetricAdded symm) (fromNew hx)) (fromNew hy)

/-- Odd-component count of a finite list of component sizes. -/
def oddCount : List Nat → Nat
  | [] => 0
  | n::ns => n%2 + oddCount ns

private theorem oddAppend (xs ys : List Nat) : oddCount (xs++ys) = oddCount xs + oddCount ys := by
  induction xs with
  | nil => simp [oddCount]
  | cons a xs ih => simp [oddCount, ih, Nat.add_assoc]

/-- With at most two old components joined, adding one vertex decreases
the number of deletions by one and never decreases the Tutte deficiency.
The component lists enumerate sizes; the untouched list is arbitrary. -/
theorem deficiencyMonotone (touched untouched : List Nat) (h : touched.length ≤ 2) (y : Nat) :
    (oddCount (touched ++ untouched):Int) - (y+1:Int) ≤
    (oddCount ((1+touched.sum)::untouched):Int) - (y:Int) := by
  rw [oddAppend]
  cases touched with
  | nil => simp [oddCount]; omega
  | cons a xs =>
    cases xs with
    | nil => simp [oddCount]; omega
    | cons b xs =>
      cases xs with
      | nil => simp [oddCount]; omega
      | cons c xs => simp at h

#print axioms restoredReachability
#print axioms deficiencyMonotone

end Ramsey552.RestoreComponent
