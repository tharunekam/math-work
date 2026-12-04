/- SPDX-License-Identifier: Apache-2.0
Encode a genuine height-three physical root read by the number of marked
leaves in each block, grouped by its immediate child of the root.
-/
import W19ObservedQuota
namespace W19PhysicalRecordTable
open W19MarkedCuts W19ControlShape W19ShapeCodec W19ObservedQuota W19CursorTransfer

abbrev Table := List (List ℕ)

def Positive (t : Table) : Prop :=
  ∀ group ∈ t, group ≠ [] ∧ ∀ n ∈ group, 0 < n

instance (t : Table) : Decidable (Positive t) :=
  inferInstanceAs (Decidable (∀ group ∈ t, group ≠ [] ∧ ∀ n ∈ group, 0<n))

def leafCount (t : Table) : ℕ := t.flatten.sum

def digits (t : Table) : List ℕ :=
  t.length :: t.flatMap (fun group => (group.length-1) :: group.map (fun n => n-1))

private def size (v : Shape 1) : ℕ := v.length

private def group (u : Shape 2) : List ℕ := (u : List (Shape 1)).map size

private theorem positive {roots : List (Shape 2)} (non : ∀ u ∈ roots, NonemptyNodes 2 u) :
    Positive (roots.map group) := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  have ok := non u hu
  constructor
  · exact fun e => ok.1 (List.map_eq_nil_iff.mp e)
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    exact List.length_pos_iff.mpr (ok.2 v hv).1

private theorem blockDigits (v : Shape 1) : counts 1 v=[v.length-1] := by
  change (v.length-1) :: (v.flatMap fun _ => []) = _
  suffices v.flatMap (fun _ => ([] : List ℕ)) = [] by rw [this]
  induction v with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem groupDigits (u : Shape 2) : counts 2 u =
    ((group u).length-1) :: (group u).map (fun n => n-1) := by
  change List (Shape 1) at u
  change (u.length-1) :: u.flatMap (counts 1) = ((u.map size).length-1) :: (u.map size).map _
  rw [List.length_map,List.map_map]
  apply congrArg (List.cons (u.length-1))
  induction u with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,blockDigits,ih]
    rfl

private theorem keepDigits (s : List Event) :
    (s.filter keepControl).filterMap countEvent=s.filterMap countEvent := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    cases e with
    | architect n => exact congrArg (List.cons n) ih
    | builder | cut => exact ih

private theorem keepCuts (s : List Event) : (s.filter keepControl).count .cut=s.count .cut := by
  induction s with
  | nil => rfl
  | cons e s ih => cases e <;> simp [List.filter_cons,keepControl,ih]

private theorem cutLeaves (d : ℕ) (sh : Shape d) : (code d sh).count .cut=numLeaves d sh := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change List (Shape d) at sh
    change (Event.architect (sh.length-1) :: sh.flatMap (code d)).count .cut = _
    simp only [List.count_cons,reduceCtorEq,beq_iff_eq,if_false,Nat.add_zero,
      List.count_flatMap,Function.comp_def,ih,numLeaves]

private theorem groupLeaves (u : Shape 2) : numLeaves 2 u = (group u).sum := by
  have leaf (v : Shape 1) : numLeaves 1 v = v.length := by
    change List (Shape 0) at v
    change (v.map (fun _ => 1)).sum=v.length
    induction v with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  change (u.map (numLeaves 1)).sum=_
  exact congrArg List.sum (List.map_congr_left fun v _ => leaf v)

/-- The actual root convention records the top quota directly and records
every positive interior quota minus one. Every represented leaf creates
one real cut, including the root quota zero case with neither blocks nor cuts. -/
theorem actual {s : List Event} {x : Value 3} (hr : Reads (root 2) s x)
    (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ t : Table, Positive t ∧ s.filterMap countEvent = digits t ∧ s.count .cut = leafCount t := by
  obtain ⟨roots,non,ctrl⟩ := actualRootControl 2 hr hs
  refine ⟨roots.map group,positive non,?_,?_⟩
  · rw [← keepDigits s,ctrl]
    change roots.length :: (roots.flatMap (code 2)).filterMap countEvent = _
    simp only [List.filterMap_flatMap,code_counts,groupDigits,digits,List.length_map,List.flatMap_map]
  · rw [← keepCuts s,ctrl]
    simp only [List.count_cons,reduceCtorEq,beq_iff_eq,if_false,Nat.add_zero,
      List.count_flatMap,Function.comp_def,cutLeaves,groupLeaves,leafCount,List.sum_flatten,List.map_map]
end W19PhysicalRecordTable
