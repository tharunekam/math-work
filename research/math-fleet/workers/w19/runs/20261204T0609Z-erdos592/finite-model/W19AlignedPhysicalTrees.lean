/- SPDX-License-Identifier: Apache-2.0
Build the actual three retained owner trees for every common height-three
gap sequence Y followed by one extra left gap, with its genuine clocks.
-/
import W19PhysicalRounds
import W19GapSchedule
namespace W19AlignedPhysicalTrees
open W19PredictedHeader W19MaskedOwnerTree W19PrunedGaps W19OwnerTraversal
  W19TreeScheduleCertificate W19PhysicalRounds W19GapTableDecoder W19GapSchedule

inductive Height where | one | two | three
  deriving DecidableEq

def val : Height → ℕ
  | .one => 1 | .two => 2 | .three => 3

private def snoc {A : Type} : List A → A → Kids A
  | [],x => ⟨x,[]⟩
  | y::ys,x => ⟨y,ys++[x]⟩

private theorem snocItems {A : Type} (p : List A) (x : A) : (snoc p x).items=p++[x] := by
  cases p <;> rfl

structure Builder where
  previous : Tree
  blocks : List Block
  current : Block

def tree (w : Builder) : Tree := w.previous++[snoc w.blocks w.current]

def start : Builder := ⟨[],[],⟨.both,[]⟩⟩

def add (w : Builder) (h : Height) (r : HeaderReader) : Builder :=
  match h with
  | .one => ⟨w.previous,w.blocks,⟨w.current.first,w.current.rest++[r]⟩⟩
  | .two => ⟨w.previous,w.blocks++[w.current],⟨r,[]⟩⟩
  | .three => ⟨tree w,[],⟨r,[]⟩⟩

def events (h : Height) (b : Bool) (r : HeaderReader) : List Signal :=
  match h with
  | .one => [.boundary 1,.leaf (r.reads b)]
  | .two => [.boundary 2,.boundary 1,.leaf (r.reads b)]
  | .three => [.boundary 3,.boundary 2,.boundary 1,.leaf (r.reads b)]

theorem leaves_add (w : Builder) (h : Height) (r : HeaderReader) :
    leavesOf (tree (add w h r))=leavesOf (tree w)++[r] := by
  cases h <;> simp [tree,add,leavesOf,snocItems,List.flatMap_append,List.append_assoc] <;> simp [Kids.items]

theorem boundaries_add (w : Builder) (h : Height) (b : Bool) (r : HeaderReader) :
    physicalTree b (tree (add w h r))=physicalTree b (tree w)++events h b r := by
  cases h <;> simp [physicalTree,physicalGroup,physicalBlock,branch,tree,add,snocItems,
    events,List.flatMap_append,List.append_assoc] <;> simp [Kids.items,List.flatMap_append]

theorem scanEvents (h : Height) (b : Bool) (r : HeaderReader) :
    scan 0 (events h b r)=if r.reads b then ([val h],0) else ([],val h) := by
  cases h <;> cases r <;> cases b <;> rfl

private theorem joinScan (k : ℕ) (xs ys : List Signal) :
    scan k (xs++ys)=
      let x := scan k xs; let y := scan x.2 ys; (x.1++y.1,y.2) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | boundary => exact ih _
    | leaf b => cases b with
      | false => exact ih _
      | true => simp [scan,ih]

def commonTree (Y : List Height) := Y.foldl (fun w h => add w h .both) start

theorem prefixLeaves (Y : List Height) : leavesOf (tree (commonTree Y))=List.replicate (Y.length+1) .both := by
  induction Y using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys h ih =>
    change leavesOf (tree ((ys++[h]).foldl _ start))=_
    rw [List.foldl_append]
    change leavesOf (tree (add (commonTree ys) h .both))=_
    rw [leaves_add,ih]
    simpa using (List.replicate_append_replicate (n:=ys.length+1) (m:=1) (a:=HeaderReader.both))

theorem prefixScan (Y : List Height) (b : Bool) :
    scan 0 (physicalTree b (tree (commonTree Y)))=(3::Y.map val,0) := by
  induction Y using List.reverseRecOn with
  | nil => cases b <;> rfl
  | append_singleton ys h ih =>
    change scan 0 (physicalTree b (tree ((ys++[h]).foldl _ start)))=_
    rw [List.foldl_append]
    change scan 0 (physicalTree b (tree (add (commonTree ys) h .both)))=_
    simp only [boundaries_add,joinScan,ih,scanEvents,HeaderReader.reads,if_true,List.map_append]
    rfl

theorem extendedProfile (Y : List Height) (j : Height) (r : HeaderReader) (b : Bool) :
    actual b (tree (add (commonTree Y) j r))=(true,Y.map val ++ (if r.reads b then [val j] else [])) := by
  unfold actual
  simp only [boundaries_add,joinScan,prefixScan,scanEvents]
  cases r.reads b <;> simp [profile]

theorem prefixProfile (Y : List Height) (b : Bool) : actual b (tree (commonTree Y))=(true,Y.map val) := by
  unfold actual
  rw [prefixScan]
  rfl

/-- A contains the common all-both tree plus a final both leaf; B changes
only that leaf to second. C is precisely the common all-both commonTree. -/
theorem realize (Y : List Height) (j : Height) :
    ∃ x y z : Tree,
      actual false x=(true,Y.map val++[val j]) ∧ actual true x=(true,Y.map val++[val j]) ∧
      actual false y=(true,Y.map val) ∧ actual true y=(true,Y.map val++[val j]) ∧
      actual false z=(true,Y.map val) ∧ actual true z=(true,Y.map val) ∧
      Ordered (initialWorld x y z) (itinerary (Y.length+1)) := by
  let w := commonTree Y
  refine ⟨tree (add w j .both),tree (add w j .second),tree w,?_,?_,?_,?_,prefixProfile Y false,
    prefixProfile Y true,?_⟩
  · exact extendedProfile Y j .both false
  · exact extendedProfile Y j .both true
  · simpa [HeaderReader.reads] using extendedProfile Y j .second false
  · exact extendedProfile Y j .second true
  · apply ordered
    · rw [leaves_add,prefixLeaves]
    · rw [leaves_add,prefixLeaves]
    · exact prefixLeaves Y

end W19AlignedPhysicalTrees
