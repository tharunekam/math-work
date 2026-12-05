import RestoreComponent

namespace Ramsey552.FiniteRestore
open Ramsey552.RestoreComponent

/-- Labels classify path components. Unused labels contribute zero. -/
structure Coding (V I : Type) (E : V → V → Prop) where
  owner : V → I
  correct : ∀ x y, Walk E x y ↔ owner x = owner y

/-- Two possibly empty slots for touched classes, plus untouched classes. -/
def mergeOwner {V J : Type} (o : V → Sum Bool J) : Option V → Option J
  | none => none
  | some x => match o x with
    | .inl _ => none
    | .inr j => some j

def IsTouched {J : Type} : Sum Bool J → Prop
  | .inl _ => True
  | .inr _ => False

/-- Classifies the actual path relation after restoring a vertex. -/
def restoreCode {V J : Type} {E : V → V → Prop} {l : V → Prop}
    (symm : ∀ u v, E u v → E v u) (P : Coding V (Sum Bool J) E)
    (touch : ∀ x, Touched E l x ↔ IsTouched (P.owner x)) :
    Coding (Option V) (Option J) (Added E l) where
  owner := mergeOwner P.owner
  correct := by
    intro x y
    rw [restoredReachability symm]
    cases x with
    | none =>
      cases y with
      | none => simp [Merged, mergeOwner]
      | some v => cases hv : P.owner v <;> simp [Merged, mergeOwner, touch, hv, IsTouched]
    | some u =>
      cases y with
      | none => cases hu : P.owner u <;> simp [Merged, mergeOwner, touch, hu, IsTouched]
      | some v =>
        cases hu : P.owner u <;> cases hv : P.owner v <;>
          simp [Merged, mergeOwner, touch, hu, hv, IsTouched, P.correct]

/-- Cardinality of a class in a vertex enumeration. -/
def pop {V I : Type} [DecidableEq I] (o : V → I) (i : I) : List V → Nat
  | [] => 0
  | v::vs => (if o v = i then 1 else 0) + pop o i vs

private theorem oldSlots {V J : Type} [DecidableEq J] (o : V → Sum Bool J) (vs : List V) :
    pop (mergeOwner o) none (vs.map some) =
      pop o (.inl false) vs + pop o (.inl true) vs := by
  induction vs with
  | nil => simp [pop]
  | cons v vs ih =>
    cases ho : o v with
    | inl b => cases b <;> simp [pop, mergeOwner, ho, ih] <;> omega
    | inr j => simp [pop, mergeOwner, ho, ih]

private theorem keepSlot {V J : Type} [DecidableEq J] (o : V → Sum Bool J)
    (j : J) (vs : List V) :
    pop (mergeOwner o) (some j) (vs.map some) = pop o (.inr j) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases ho : o v <;> simp [pop, mergeOwner, ho, ih]

/-- Number of odd classes of the path relation in a finite coding. -/
def codedOdd {V I : Type} [DecidableEq I] {E : V → V → Prop} (P : Coding V I E)
    (vs : List V) (labels : List I) : Nat :=
  oddCount (labels.map (fun i => pop P.owner i vs))

structure Enumeration (V : Type) where
  elems : List V
  nodup : elems.Nodup
  covers : ∀ v, v ∈ elems

/-- Adding a vertex adjacent to at most two occupied reachability classes
never lowers the deficiency. The finite vertex and label enumerations
count each vertex and each occupied component exactly once. -/
theorem oddDeficiencyRestore {V J : Type} [DecidableEq J]
    {E : V → V → Prop} {l : V → Prop} (symm : ∀ u v, E u v → E v u)
    (P : Coding V (Sum Bool J) E)
    (touch : ∀ x, Touched E l x ↔ IsTouched (P.owner x))
    (verts : Enumeration V) (classes : Enumeration J) (y : Nat) :
    (codedOdd P verts.elems ([.inl false, .inl true] ++ classes.elems.map Sum.inr):Int) -
      (y+1:Int) ≤
    (codedOdd (restoreCode symm P touch) (none :: verts.elems.map some)
      (none :: classes.elems.map some):Int) - (y:Int) := by
  let a := pop P.owner (.inl false) verts.elems
  let b := pop P.owner (.inl true) verts.elems
  let rem := classes.elems.map (fun j => pop P.owner (.inr j) verts.elems)
  have newSlots : pop (mergeOwner P.owner) none (none :: verts.elems.map some) = 1+a+b := by
    simp [pop, mergeOwner, oldSlots, a, b, Nat.add_assoc]
  have old (j : J) : pop (mergeOwner P.owner) (some j) (none::verts.elems.map some) =
      pop P.owner (.inr j) verts.elems := by simp [pop, mergeOwner, keepSlot]
  have oldList : codedOdd P verts.elems ([.inl false,.inl true]++classes.elems.map Sum.inr)
      = oddCount ([a,b]++rem) := by simp [codedOdd,a,b,rem,List.map_map,Function.comp_def]
  have newList : codedOdd (restoreCode symm P touch) (none::verts.elems.map some)
      (none::classes.elems.map some) = oddCount ((1+a+b)::rem) := by
    simp [codedOdd, restoreCode, rem, List.map_map, Function.comp_def, newSlots, old]
  rw [oldList, newList]
  simpa [Nat.add_assoc] using deficiencyMonotone [a,b] rem (by simp) y

#print axioms restoreCode
#print axioms oddDeficiencyRestore

end Ramsey552.FiniteRestore
