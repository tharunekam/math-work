/-
SPDX-License-Identifier: Apache-2.0
Lift physical blocks to leaf labels and intrinsic four-level heights before
sampling. Adding heights does not alter any key, leaf, or run boundary.
-/
import W19EmissionBlocks
import W19SortedTimeline
namespace W19DecoratedEmission
open W19FreedomProgram W19EmissionBlocks W19SortedTimeline
abbrev Leaf := Token × Fin 4
abbrev Decor := Bool × List Leaf

def erase (d : Decor) : Block := (d.1,d.2.map Prod.fst)
def takeSide (s : Bool) : List Decor → List Leaf
  | [] => []
  | (o,x)::gs => if o=s then x ++ takeSide s gs else takeSide s gs

theorem liftBlocks (gs : List Block) (as bs : List Leaf)
    (ha : as.map Prod.fst = proj false gs) (hb : bs.map Prod.fst = proj true gs) :
    ∃ ds, ds.map erase = gs ∧ takeSide false ds = as ∧ takeSide true ds = bs := by
  induction gs generalizing as bs with
  | nil =>
    have ea : as=[] := List.map_eq_nil_iff.mp ha
    have eb : bs=[] := List.map_eq_nil_iff.mp hb
    exact ⟨[],rfl,ea.symm,eb.symm⟩
  | cons g gs ih =>
    obtain ⟨o,x⟩ := g
    cases o
    · simp only [proj,Bool.false_eq_true,if_false] at ha hb
      obtain ⟨u,v,h,h₁,h₂⟩ := List.map_eq_append_iff.mp ha
      obtain ⟨ds,he,hl,hr⟩ := ih v bs h₂ hb
      refine ⟨(false,u)::ds,?_,?_,?_⟩ <;> simp [erase,takeSide,h₁,he,hl,hr,h]
    · simp only [proj,Bool.true_eq_false,if_false] at ha hb
      obtain ⟨u,v,h,h₁,h₂⟩ := List.map_eq_append_iff.mp hb
      obtain ⟨ds,he,hl,hr⟩ := ih as v ha h₂
      refine ⟨(true,u)::ds,?_,?_,?_⟩ <;> simp [erase,takeSide,h₁,he,hl,hr,h]

def stamp (o : Bool) (s : ℕ) : List Leaf → List (Event (Fin 4))
  | [] => []
  | (t,h)::xs => let n := s+1+t.1; ⟨n,o,h⟩ :: stamp o n xs

def own (s : ℕ) : List Leaf → List (ℕ × Fin 4)
  | [] => []
  | (t,h)::xs => let n := s+1+t.1; (n,h) :: own n xs

theorem stamp_times (o : Bool) (s : ℕ) (xs : List Leaf) :
    (stamp o s xs).map Event.time = labels s (xs.map Prod.fst) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases x; simp [stamp,labels,ih]

theorem stamp_side (d o : Bool) (s : ℕ) (xs : List Leaf) :
    sideList d (stamp o s xs) = if o=d then own s xs else [] := by
  induction xs generalizing s with
  | nil => cases o <;> cases d <;> rfl
  | cons x xs ih => cases x; cases o <;> cases d <;> simp [sideList,stamp,own,ih]

theorem own_append (s : ℕ) (xs ys : List Leaf) :
    own s (xs++ys) = own s xs ++ own (lastAt s (xs.map Prod.fst)) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases x; simp [own,lastAt,ih]

private theorem side_append (d : Bool) (es fs : List (Event (Fin 4))) :
    sideList d (es++fs) = sideList d es ++ sideList d fs := by
  induction es with
  | nil => rfl
  | cons e es ih => by_cases h : e.side=d <;> simp [sideList,h,ih]

def events (a b : ℕ) : List Decor → List (Event (Fin 4))
  | [] => []
  | (false,xs)::ds => stamp false a xs ++ events (lastAt a (xs.map Prod.fst)) b ds
  | (true,xs)::ds => stamp true b xs ++ events a (lastAt b (xs.map Prod.fst)) ds

theorem event_keys (a b : ℕ) (ds : List Decor) :
    (events a b ds).map Event.time = keys a b (ds.map erase) := by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨o,xs⟩ := d; cases o <;> simp [events,erase,keys,stamp_times,ih]

theorem event_side (o : Bool) (a b : ℕ) (ds : List Decor) :
    sideList o (events a b ds) = own (if o then b else a) (takeSide o ds) := by
  induction ds generalizing a b with
  | nil => cases o <;> rfl
  | cons d ds ih =>
    obtain ⟨s,xs⟩ := d
    cases s <;> cases o <;> simp [events,takeSide,side_append,stamp_side,own_append,ih]

end W19DecoratedEmission
