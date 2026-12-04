/- SPDX-License-Identifier: Apache-2.0
Realize an arbitrary nonempty list of (crossing height, leaf mask) as a
height-three physical owner tree, reading its exact retained gap maxima.
-/
import W19AlignedPhysicalTrees
namespace W19LeafTape
open W19PredictedHeader W19MaskedOwnerTree W19PrunedGaps W19GapTableDecoder W19GapSchedule
  W19OwnerTraversal W19AlignedPhysicalTrees
abbrev Tape := List (Height × HeaderReader)

def heard (b : Bool) (k : ℕ) : Tape → List ℕ
  | [] => []
  | (h,r)::ts =>
    if r.reads b then max k (val h) :: heard b 0 ts else heard b (max k (val h)) ts

def signals (b : Bool) (ts : Tape) := ts.flatMap (fun v => events v.1 b v.2)

private theorem scanOp (b : Bool) (k : ℕ) (h : Height) (r : HeaderReader) (tail : List Signal) :
    (scan k (events h b r ++ tail)).1 =
      if r.reads b then max k (val h)::(scan 0 tail).1 else (scan (max k (val h)) tail).1 := by
  cases h <;> cases r <;> cases b <;> simp [events,scan,val,HeaderReader.reads]

theorem scanned (b : Bool) (k : ℕ) (ts : Tape) : (scan k (signals b ts)).1=heard b k ts := by
  induction ts generalizing k with
  | nil => rfl
  | cons v ts ih =>
    obtain ⟨h,r⟩ := v
    change (scan k (events h b r++signals b ts)).1=_
    rw [scanOp]; simp only [heard,ih]

def seed (r : HeaderReader) : Builder := ⟨[],[],⟨r,[]⟩⟩
def extend (w : Builder) (ts : Tape) := ts.foldl (fun w op => add w op.1 op.2) w

private theorem extendFacts (w : Builder) (ts : Tape) (b : Bool) :
    leavesOf (tree (extend w ts))=leavesOf (tree w)++ts.map Prod.snd ∧
    physicalTree b (tree (extend w ts))=physicalTree b (tree w)++signals b ts := by
  induction ts using List.reverseRecOn with
  | nil => simp [extend,signals]
  | append_singleton ts v ih =>
    have eq : extend w (ts++[v])=add (extend w ts) v.1 v.2 := by simp [extend,List.foldl_append]
    rw [eq,leaves_add,boundaries_add,ih.1,ih.2]
    simp [signals,List.flatMap_append,List.append_assoc]

theorem realize {ts : Tape} {hs : List Height} (start : ts.map Prod.fst=.three::hs) :
    ∃ t : Tree, leavesOf t=ts.map Prod.snd ∧ ∀ b, actual b t=profile (heard b 0 ts) := by
  cases ts with
  | nil => contradiction
  | cons v ts =>
    obtain ⟨h,r⟩ := v
    have first := (List.cons.inj start).1
    change h=Height.three at first
    subst h
    let w := seed r
    refine ⟨tree (extend w ts),?_,?_⟩
    · exact (extendFacts w ts false).1
    · intro b
      unfold actual
      rw [(extendFacts w ts b).2]
      change profile (scan 0 (events .three b r ++ signals b ts)).1=_
      exact congrArg profile (scanned b 0 ((.three,r)::ts))

def paint (hs : List Height) (r : HeaderReader) : Tape := hs.map (fun h => (h,r))
def peak (k : ℕ) (hs : List Height) := hs.foldl (fun n h => max n (val h)) k

theorem stamp (hs : List Height) (r : HeaderReader) :
    (paint hs r).map Prod.fst=hs ∧ (paint hs r).map Prod.snd=List.replicate hs.length r := by
  induction hs with
  | nil => exact ⟨rfl,rfl⟩
  | cons h hs ih =>
    exact ⟨congrArg (List.cons h) ih.1,by simpa [paint,List.replicate_succ] using congrArg (List.cons r) ih.2⟩

theorem hearing (b : Bool) (hs : List Height) (r : HeaderReader) (on : r.reads b=true) (tail : Tape) :
    heard b 0 (paint hs r++tail)=hs.map val++heard b 0 tail := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simpa [heard,paint,on] using congrArg (List.cons (val h)) ih

theorem silent (b : Bool) (k : ℕ) (hs : List Height) (r : HeaderReader) (off : r.reads b=false) (tail : Tape) :
    heard b k (paint hs r++tail)=heard b (peak k hs) tail := by
  induction hs generalizing k with
  | nil => rfl
  | cons h hs ih => simpa [heard,paint,peak,off] using ih (max k (val h))

theorem peakBound {k : ℕ} {hs : List Height} (le : ∀ h∈hs,val h≤k) : peak k hs=k := by
  induction hs with
  | nil => rfl
  | cons v vs ih =>
    change peak (max k (val v)) vs=k
    rw [Nat.max_eq_left (le v (by simp))]
    exact ih (fun h hh => le h (by simp [hh]))

theorem threeBound (hs : List Height) : peak 3 hs=3 :=
  peakBound (fun h _ => by cases h <;> decide)
end W19LeafTape
