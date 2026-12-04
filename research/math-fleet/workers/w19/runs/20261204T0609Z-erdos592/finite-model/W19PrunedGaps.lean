/- SPDX-License-Identifier: Apache-2.0
The maximum physical crossing accumulated between consecutive retained
leaves is the crossing in the corresponding pruned owner tree.
-/
import W19MaskedOwnerTree
namespace W19PrunedGaps
open W19MaskedOwnerTree W19PredictedHeader W19PhysicalRecordTable

inductive Signal where
  | boundary (height : ℕ)
  | leaf (marked : Bool)

/-- Boundary heights accumulate until the reader actually marks a leaf.
The first value includes the opening of the whole tree. -/
def scan (k : ℕ) : List Signal → List ℕ × ℕ
  | [] => ([],k)
  | .boundary d :: tail => scan (max k d) tail
  | .leaf false :: tail => scan k tail
  | .leaf true :: tail => let z := scan 0 tail; (k::z.1,z.2)

private theorem scanAppend (k : ℕ) (xs ys : List Signal) :
    scan k (xs++ys)=
      let x := scan k xs; let y := scan x.2 ys; (x.1++y.1,y.2) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | boundary d => exact ih _
    | leaf m =>
      cases m with
      | false => exact ih _
      | true => simp [scan,ih]

def EqualAt (d : ℕ) (x y : List ℕ × ℕ) := x.1=y.1 ∧ max x.2 d=max y.2 d

private theorem raise {k j d h : ℕ} (dh : d≤h) (e : max k d=max j d) : max k h=max j h := by
  calc max k h = max (max k d) h := by rw [Nat.max_assoc,Nat.max_eq_right dh]
       _ = max (max j d) h := congrArg (fun n => max n h) e
       _ = max j h := by rw [Nat.max_assoc,Nat.max_eq_right dh]

def branch {A : Type} (d : ℕ) (emit : A → List Signal) (xs : List A) :=
  xs.flatMap (fun x => .boundary d :: emit x)

private theorem branchMap {A B : Type} (d : ℕ) (emit : B → List Signal) (f : A → B) (xs : List A) :
    branch d emit (xs.map f)=branch d (fun x => emit (f x)) xs := by simp [branch,List.flatMap_map]

private theorem branchConst {A : Type} (d : ℕ) (emit : List Signal) (xs : List A) :
    branch d (fun _ => emit) xs=(List.replicate xs.length (.boundary d :: emit)).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [branch,List.replicate_succ] using congrArg (List.append (.boundary d::emit)) ih

/-- A skipped child can change the pending maximum only within the level
of this forest. The next sibling boundary absorbs that entire change. -/
theorem forest {A : Type} (d h : ℕ) (dh : d≤h) (read : A → Bool)
    (physical pruned : A → List Signal)
    (one : ∀ x k, EqualAt d (scan k (physical x)) (scan k (if read x then pruned x else [])))
    (xs : List A) (k j : ℕ) (same : max k h=max j h) :
    EqualAt h (scan k (branch h physical xs)) (scan j (branch h pruned (xs.filter read))) := by
  induction xs generalizing k j with
  | nil => exact ⟨rfl,same⟩
  | cons a xs ih =>
    let v := scan (max k h) (physical a)
    have full := one a (max k h)
    cases e : read a with
    | false =>
      change EqualAt h (scan (max k h) (physical a ++ branch h physical xs)) _
      have skip : (a::xs).filter read=xs.filter read := by simp [e]
      rw [skip,scanAppend]
      have part : v.1=[] ∧ max v.2 d=max (max k h) d := by simpa [e,scan,EqualAt,v] using full
      have bound : max v.2 h=max j h := by
        have z := raise dh part.2
        simpa [Nat.max_assoc,same] using z
      obtain ⟨out,tail⟩ := ih v.2 j bound
      exact ⟨by change v.1++_= _; rw [part.1,List.nil_append]; exact out,tail⟩
    | true =>
      have keep : (a::xs).filter read=a::xs.filter read := by simp [e]
      rw [keep]
      change EqualAt h (scan (max k h) (physical a ++ branch h physical xs))
        (scan (max j h) (pruned a ++ branch h pruned (xs.filter read)))
      rw [scanAppend,scanAppend]
      let w := scan (max j h) (pruned a)
      have part : v.1=w.1 ∧ max v.2 d=max w.2 d := by simpa [v,w,e,EqualAt,same] using full
      obtain ⟨out,tail⟩ := ih v.2 w.2 (raise dh part.2)
      exact ⟨congrArg₂ List.append part.1 out,tail⟩

def physicalBlock (b : Bool) (x : Block) := branch 1 (fun r => [.leaf (r.reads b)]) x.items
def physicalGroup (b : Bool) (x : Group) := branch 2 (physicalBlock b) x.items
def physicalTree (b : Bool) (t : Tree) := branch 3 (physicalGroup b) t

def bareBlock (n : ℕ) := (List.replicate n [Signal.boundary 1,.leaf true]).flatten
def bareGroup (g : List ℕ) := branch 2 bareBlock g
def bareTree (t : Table) := branch 3 bareGroup t

private theorem block (b : Bool) (x : Block) (k : ℕ) :
    EqualAt 1 (scan k (physicalBlock b x))
      (scan k (if (blockTag x).reads b then bareBlock (blockCount b x) else [])) := by
  have pr := forest 0 1 (by decide) (fun r : HeaderReader => r.reads b)
    (fun r => [.leaf (r.reads b)]) (fun _ => [.leaf true]) (fun r a => by
      cases r.reads b <;> simp [scan,EqualAt]) x.items k k rfl
  rw [branchConst] at pr
  change EqualAt 1 _ (scan k (bareBlock (blockCount b x))) at pr
  cases e : (blockTag x).reads b with
  | true => exact pr
  | false =>
    have z := Nat.eq_zero_of_not_pos (fun p => Bool.noConfusion (((blockPos b x).1 p).symm.trans e))
    simpa [z,bareBlock,physicalBlock] using pr

private theorem group (b : Bool) (x : Group) (k : ℕ) :
    EqualAt 2 (scan k (physicalGroup b x))
      (scan k (if (groupTag x).reads b then bareGroup (groupTable b x) else [])) := by
  have pr := forest 1 2 (by decide) (fun v => (blockTag v).reads b) (physicalBlock b)
    (fun v => bareBlock (blockCount b v)) (block b) x.items k k rfl
  have eq : bareGroup (groupTable b x)=_ := branchMap 2 bareBlock (blockCount b) _
  rw [← eq] at pr
  cases e : (groupTag x).reads b with
  | true => exact pr
  | false =>
    have z := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos
      (fun p => Bool.noConfusion (((groupPos b x).1 p).symm.trans e)))
    simpa [z,bareGroup,physicalGroup,branch] using pr

/-- The static schedule's max-over-skipped-crossings rule produces precisely
the gap word of the reader's own positive table, including a leading height
three whenever that reader has a leaf. Unread terminal gaps are discarded. -/
theorem projected (b : Bool) (t : Tree) :
    (scan 0 (physicalTree b t)).1=(scan 0 (bareTree (table b t))).1 := by
  have pr := forest 2 3 (by decide) (fun v => (groupTag v).reads b) (physicalGroup b)
    (fun v => bareGroup (groupTable b v)) (group b) t 0 0 rfl
  exact pr.1.trans (congrArg (fun s => (scan 0 s).1) (branchMap 3 bareGroup (groupTable b) _).symm)
end W19PrunedGaps
