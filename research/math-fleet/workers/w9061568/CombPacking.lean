import Init.Data.List.FinRange
import Init.Data.List.Nat.Pairwise
import Init.Data.List.Perm
import Init.Omega

namespace FourPointLines.CombPacking

universe u v w

/-- Read a word from right to left: its head is the move into the final
cell, and its tail is the address of that cell's parent. -/
def walk {D : Type u} {F : Type v} (step : D → F → Option F) (root : F) :
    List D → Option F
  | [] => some root
  | d :: parent => (walk step root parent).bind (step d)

/-- Undo the same word, starting at its final frame. -/
def rewind {D : Type u} {F : Type v} (back : D → F → Option F) :
    List D → Option F → Option F
  | [], candidate => candidate
  | d :: parent, candidate => rewind back parent (candidate.bind (back d))

/-- All transitions used by a word, as (parent address, next direction). -/
def ancestry {D : Type u} : List D → List (List D × D)
  | [] => []
  | d :: parent => (parent, d) :: ancestry parent

/-- A reversible successful path determines its starting frame from the end. -/
theorem recover_root {D : Type u} {F : Type v} (step back : D → F → Option F)
    (inverse : ∀ d f g, step d f = some g → back d g = some f)
    (root : F) (path : List D) {p : F} (visited : walk step root path = some p) :
    rewind back path (some p) = some root := by
  induction path generalizing p with
  | nil => exact visited.symm
  | cons d parent ih =>
    cases hp : walk step root parent with
    | none => simp [walk, hp] at visited
    | some q =>
      have hstep : step d q = some p := by simpa [walk,hp] using visited
      change rewind back parent (back d p) = some root
      rw [inverse d q p hstep]
      exact ih hp

/-- Every failed walk has a first failed transition. Its parent was reached. -/
theorem first_failure {D : Type u} {F : Type v} (step : D → F → Option F)
    (root : F) (path : List D) (failed : walk step root path = none) :
    ∃ edge ∈ ancestry path, ∃ p, walk step root edge.1 = some p ∧ step edge.2 p = none := by
  induction path with
  | nil => cases failed
  | cons d parent ih =>
    cases hp : walk step root parent with
    | none =>
      obtain ⟨edge,he,p,hit,stop⟩ := ih hp
      exact ⟨edge,List.mem_cons_of_mem _ he,p,hit,stop⟩
    | some p =>
      exact ⟨(parent,d),List.mem_cons_self,p,hp,by simpa [walk,hp] using failed⟩

private def candidates {D : Type u} {F : Type v} {S : Type w}
    (back : D → F → Option F) (slots : D → S → Bool → Option F)
    (edges : List (List D × D)) (sides : List S) : List (Option F) :=
  edges.flatMap fun e => sides.flatMap fun s =>
    [rewind back e.1 (slots e.2 s false), rewind back e.1 (slots e.2 s true)]

private theorem candidates_length {D : Type u} {F : Type v} {S : Type w}
    (back : D → F → Option F) (slots : D → S → Bool → Option F)
    (edges : List (List D × D)) (sides : List S) :
    (candidates back slots edges sides).length = edges.length * (2*sides.length) := by
  have per (e : List D × D) :
      (sides.flatMap fun s => [rewind back e.1 (slots e.2 s false),
        rewind back e.1 (slots e.2 s true)]).length = 2*sides.length := by
    induction sides with
    | nil => rfl
    | cons side rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  induction edges with
  | nil => simp [candidates]
  | cons e rest ih =>
    change ((sides.flatMap fun s => [rewind back e.1 (slots e.2 s false),
      rewind back e.1 (slots e.2 s true)]) ++ candidates back slots rest sides).length = _
    rw [List.length_append, per, ih, List.length_cons, Nat.add_mul rest.length 1 (2*sides.length), Nat.one_mul]
    exact Nat.add_comm _ _

private theorem nodup_some {F : Type v} (xs : List F) (h : xs.Nodup) :
    (xs.map some).Nodup := by
  apply List.Pairwise.map some _ h
  intro a b hab heq
  exact hab (Option.some.inj heq)

/-- For each exposed side and direction, two local slots list the possible
frames which cannot cross that side. A failed root-to-node path along the
given edges reconstructs its own root by reversible moves. -/
theorem reversible_packing {D : Type u} {F : Type v} {S : Type w}
    (step back : D → F → Option F) (inverse : ∀ d f g, step d f = some g → back d g = some f)
    (roots : List F) (distinct : roots.Nodup) (edges : List (List D × D)) (sides : List S)
    (slots : D → S → Bool → Option F)
    (exposed : ∀ d p, step d p = none → ∃ s ∈ sides, ∃ b, slots d s b = some p)
    (blocked : ∀ f ∈ roots, ∃ path, walk step f path = none ∧ ancestry path ⊆ edges) :
    roots.length ≤ edges.length * (2*sides.length) := by
  have cover : roots.map some ⊆ candidates back slots edges sides := by
    intro v hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
    obtain ⟨path,bad,tree⟩ := blocked f hf
    obtain ⟨e,he,p,hit,stop⟩ := first_failure step f path bad
    obtain ⟨s,hs,b,slot⟩ := exposed e.2 p stop
    have recover := recover_root step back inverse f e.1 hit
    apply List.mem_flatMap.mpr
    refine ⟨e,tree he,List.mem_flatMap.mpr ⟨s,hs,?_⟩⟩
    cases b with
    | false => simp [slot, recover]
    | true => simp [slot, recover]
  have bound := (nodup_some roots distinct).length_le_of_subset cover
  simpa only [List.length_map,candidates_length] using bound

inductive Move | east | north
  deriving DecidableEq
open Move

/-- The comb's spine runs east from its root. Four teeth run north. -/
def address (i j : Fin 4) : List Move := List.replicate j.val north ++ List.replicate i.val east

/-- One edge joins each of the fifteen nonroot cells to its parent. -/
def combEdges : List (List Move × Move) :=
  [(address 0 0,east), (address 1 0,east), (address 2 0,east),
   (address 0 0,north), (address 0 1,north), (address 0 2,north),
   (address 1 0,north), (address 1 1,north), (address 1 2,north),
   (address 2 0,north), (address 2 1,north), (address 2 2,north),
   (address 3 0,north), (address 3 1,north), (address 3 2,north)]

theorem comb_ancestry : ∀ i j : Fin 4, ancestry (address i j) ⊆ combEdges := by decide

def all_cells_reached {F : Type v} (step : Move → F → Option F) (f : F) : Prop :=
  ∀ i j : Fin 4, walk step f (address i j) ≠ none

/-- Label the eight frames of each regular square by the finite range
of size 8G. A failed move has two possible frames per exposed side when
its direction is specified. If no frame reaches the complete 4×4 comb,
the fifteen possible first-failure locations give 8G ≤ 30U. -/
theorem square_frame_bound (G U : Nat) (step back : Move → Fin (8*G) → Option (Fin (8*G)))
    (inverse : ∀ d f g, step d f = some g → back d g = some f)
    (slots : Move → Fin U → Bool → Option (Fin (8*G)))
    (exposed : ∀ d p, step d p = none → ∃ s b, slots d s b = some p)
    (noPatch : ∀ f, ¬ all_cells_reached step f) : 8*G ≤ 30*U := by
  have blocked (f : Fin (8*G)) : ∃ path, walk step f path = none ∧ ancestry path ⊆ combEdges := by
    apply Classical.byContradiction
    intro hn
    apply noPatch f
    intro i j fail
    exact hn ⟨address i j,fail,comb_ancestry i j⟩
  have h := reversible_packing step back inverse (List.finRange (8*G)) (List.nodup_finRange _)
    combEdges (List.finRange U) slots (fun d p stop => by
      obtain ⟨s,b,hs⟩ := exposed d p stop
      exact ⟨s,List.mem_finRange s,b,hs⟩) (fun f _ => blocked f)
  rw [List.length_finRange, List.length_finRange] at h
  change 8*G ≤ 15*(2*U) at h
  omega

/-- A frame label consists of its square index and its dihedral orientation.
The first four orientations put the north side a quarter-turn counterclockwise
from the east side; the other four use the opposite handedness. -/
def squareOf {G : Nat} (f : Fin (8*G)) : Fin G :=
  ⟨f.val / 8, by have h := f.isLt; omega⟩

def orientationOf {G : Nat} (f : Fin (8*G)) : Fin 8 :=
  ⟨f.val % 8, Nat.mod_lt _ (by decide)⟩

def frameLabel {G : Nat} (q : Fin G) (o : Fin 8) : Fin (8*G) :=
  ⟨8*q.val+o.val, by have h := q.isLt; have h' := o.isLt; omega⟩

theorem reassemble {G : Nat} (f : Fin (8*G)) :
    frameLabel (squareOf f) (orientationOf f) = f := by
  apply Fin.ext
  change 8*(f.val/8) + f.val%8 = f.val
  omega

def physicalSide (d : Move) (o : Fin 8) : Fin 4 :=
  let shift := match d with
    | east => 0
    | north => if o.val < 4 then 1 else 3
  ⟨(o.val+shift)%4, Nat.mod_lt _ (by decide)⟩

def orientationAt (d : Move) (side : Fin 4) (reflected : Bool) : Fin 8 :=
  let shift := match d with
    | east => 0
    | north => if reflected then 1 else 3
  let base := (side.val+shift)%4
  ⟨base+(if reflected then 4 else 0), by
    have h : base < 4 := Nat.mod_lt _ (by decide)
    cases reflected <;> simp <;> omega⟩

/-- At a specified physical side and attempted direction, the handedness
of the frame determines its orientation. -/
theorem recover_orientation (d : Move) : ∀ o : Fin 8,
    orientationAt d (physicalSide d o) (decide (4 ≤ o.val)) = o := by
  cases d <;> decide

/-- The local two-frame bound is a consequence of the dihedral orientation
labels. The only boundary hypothesis says that a failed move attempts an
exposed physical side of its square. -/
theorem exposed_square_frame_bound (G U : Nat)
    (step back : Move → Fin (8*G) → Option (Fin (8*G)))
    (inverse : ∀ d f g, step d f = some g → back d g = some f)
    (boundary : Fin U → Fin G × Fin 4)
    (exposed : ∀ d f, step d f = none →
      ∃ u, boundary u = (squareOf f, physicalSide d (orientationOf f)))
    (noPatch : ∀ f, ¬ all_cells_reached step f) : 8*G ≤ 30*U := by
  let slots (d : Move) (u : Fin U) (b : Bool) : Option (Fin (8*G)) :=
    some (frameLabel (boundary u).1 (orientationAt d (boundary u).2 b))
  apply square_frame_bound G U step back inverse slots _ noPatch
  intro d f fail
  obtain ⟨u,h⟩ := exposed d f fail
  refine ⟨u,decide (4 ≤ (orientationOf f).val),?_⟩
  unfold slots
  rw [h]
  change some (frameLabel (squareOf f)
    (orientationAt d (physicalSide d (orientationOf f)) (decide (4 ≤ (orientationOf f).val)))) = some f
  rw [recover_orientation, reassemble]

#print axioms recover_root
#print axioms first_failure
#print axioms reversible_packing
#print axioms square_frame_bound
#print axioms recover_orientation
#print axioms exposed_square_frame_bound

end FourPointLines.CombPacking
