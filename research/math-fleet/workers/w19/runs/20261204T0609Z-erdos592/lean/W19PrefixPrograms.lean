/-
SPDX-License-Identifier: Apache-2.0
Arbitrary well-founded natural branching, including nonuniform unbounded
finite path lengths. A true member of the supplied leaf family is returned
by each completion. Skipped unary chains contribute all their physical tokens.
-/
import W19PrefixTree
import W19BranchRank
import W19SuffixAlphabet
namespace W19PrefixPrograms
open Ordinal Set W19PrefixTree W19MarkedForest W19FreedomProgram W19BranchRank
open W19ShortlexFreedom W19BoundedFreedom

def mkTuple : (xs : List ℕ) → Tuple ℕ xs.length
  | [] => PUnit.unit
  | x::xs => toLex (x,mkTuple xs)

def word (xs : List ℕ) : Word ℕ := ⟨xs.length,mkTuple xs⟩

theorem children_word (xs : List ℕ) : children (word xs) = xs := by
  change tupleList xs.length (mkTuple xs) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

def code (t : Tree) (x : Leaf t) : Word ℕ := word (path t x)

def model (t : Tree) : Model 1 (Leaf t) where
  raw x := W19FourLevelExtraction.m1.raw (code t x)
  paint x ts sh := W19FourLevelExtraction.m1.paint (code t x) ts sh
  filler x := W19FourLevelExtraction.m1.filler (code t x)
  faithful := by intro x ts sh h; exact W19FourLevelExtraction.m1.faithful h

def row {f : ℕ → Tree} (S : Set (Leaf (.node f))) (i : ℕ) : Set (Leaf (f i)) :=
  {x | (toLex (⟨i,x⟩ : Sigma (fun j => Leaf (f j)))) ∈ S}

def incl {f : ℕ → Tree} (S : Set (Leaf (.node f))) (i : ℕ) : row S i → S :=
  fun x => ⟨toLex ⟨i,x.1⟩,x.2⟩

theorem mono_key {f : ℕ → Tree} (S : Set (Leaf (.node f))) :
    Monotone (fun x : S => (ofLex x.1).1) := by
  intro x y xy
  rcases Sigma.Lex.le_def.mp xy with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

theorem fiber_type {f : ℕ → Tree} (S : Set (Leaf (.node f))) (i : ℕ) :
    typeLT {x : S | (ofLex x.1).1 = i} = typeLT (row S i) := by
  let e : row S i ≃o {x : S | (ofLex x.1).1 = i} :=
    { toFun := fun x => ⟨incl S i x,rfl⟩
      invFun := fun ⟨⟨⟨j,x⟩,hx⟩,hj⟩ => by
        change j=i at hj
        subst j
        exact ⟨x,hx⟩
      left_inv := by rintro ⟨x,hx⟩; rfl
      right_inv := by
        rintro ⟨⟨⟨j,x⟩,hx⟩,hj⟩
        change j=i at hj
        subst j
        rfl
      map_rel_iff' := by
        intro x y
        change toLex (⟨i,x.1⟩ : Sigma (fun j => Leaf (f j))) ≤ toLex ⟨i,y.1⟩ ↔ x.1 ≤ y.1
        constructor
        · intro hh
          rcases Sigma.Lex.le_def.mp hh with bad | ⟨_,good⟩
          · exact (Nat.lt_irrefl i bad).elim
          · exact good
        · intro hh
          exact Sigma.Lex.le_def.mpr (Or.inr ⟨rfl,hh⟩) }
  exact e.ordinalType_congr.symm

private theorem emptyForest (xs : List ℕ) : Forest leafModel xs (plain xs) [] := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .skip (leafModel.filler x) ih

def ProgramFor (t : Tree) (S : Set (Leaf t)) (fs : List (Shape 0)) : Prop :=
  ∃ p : Program S fs.length, ∀ ts r, p.Runs ts r → Forest leafModel (path t r.1) ts fs

private theorem zeroProgram (t : Tree) (S : Set (Leaf t)) (hS : power 0 ≤ typeLT S) :
    ProgramFor t S [] := by
  have h : (0 : Ordinal.{0}) < typeLT S :=
    (Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le hS
  obtain ⟨r⟩ := (Ordinal.type_ne_zero_iff_nonempty (r := (· < ·))).mp h.ne'
  refine ⟨.done (path t r.1) r,?_⟩
  intro ts x hx
  cases hx
  exact emptyForest _

theorem extract (t : Tree) : ∀ (S : Set (Leaf t)) (fs : List (Shape 0)),
    power fs.length ≤ typeLT S → ProgramFor t S fs := by
  induction t with
  | empty =>
    intro S fs h
    exact False.elim (not_le_of_gt ((Ordinal.type_set_le S).trans_lt
      (W19PrefixTree.type_empty.trans_lt (Ordinal.opow_pos _ Ordinal.omega0_pos))) h)
  | leaf =>
    intro S fs h
    rcases fs with _ | ⟨c,cs⟩
    · exact zeroProgram _ _ h
    · have hp : (1 : Ordinal.{0}) < power (cs.length+1) :=
        Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0,by exact_mod_cast (Nat.succ_ne_zero cs.length)⟩
      exact (not_le_of_gt ((Ordinal.type_set_le S).trans_lt (type_leaf.trans_lt hp)) h).elim
  | node f ih =>
    intro S fs h
    rcases fs with _ | ⟨c,cs⟩
    · exact zeroProgram _ _ h
    · rcases W19BranchRank.split _ (mono_key S) cs.length h with skip | fresh
      · obtain ⟨i,hi⟩ := skip
        obtain ⟨p,hp⟩ := ih i (row S i) (c::cs) (hi.trans_eq (fiber_type S i))
        refine ⟨(p.map (incl S i)).prepend [i],?_⟩
        intro ts x hx
        obtain ⟨us,hu,rfl⟩ := Program.runs_prepend hx
        obtain ⟨y,hy,rfl⟩ := Program.runs_map hu
        exact Forest.skip (leafModel.filler i) (hp _ _ hy)
      · choose i large hr using fresh
        have go (b : ℕ) := ih (i b) (row S (i b)) cs ((hr b).trans_eq (fiber_type S (i b)))
        choose p hp using go
        refine ⟨.ask [] (fun b => ⟨i b,large b⟩) (fun b => (p b).map (incl S (i b))),?_⟩
        intro ts x hx
        cases hx with
        | ask b hh =>
          obtain ⟨y,hy,rfl⟩ := Program.runs_map hh
          cases c
          exact Forest.mark (show leafModel.paint (i b) [(i b,true)] (some PUnit.unit) from rfl) (hp b _ _ hy)

theorem builds (t : Tree) (S : Set (Leaf t)) (c : Shape 0) (cs : List (Shape 0))
    (h : power (cs.length+1) ≤ typeLT S) : Builds (model t) S (c::cs) := by
  obtain ⟨p,hp⟩ := extract t S (c::cs) h
  have w (fs : List (Shape 0)) : (fs.map (weight 0)).sum = fs.length := by
    simp [weight]
  have hq : weight 1 (c::cs) = (c::cs).length := w _
  rw [Builds,hq]
  refine ⟨p,?_⟩
  intro ts r hr
  refine ⟨c::cs,?_,rfl⟩
  rw [show children (code t r.1) = path t r.1 from children_word _]
  exact hp _ _ hr

end W19PrefixPrograms
