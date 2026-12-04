/- SPDX-License-Identifier: Apache-2.0
The full preorder headers and cuts of one height-three physical owner tree
project onto precisely the two pruned marked trees, with no size bound.
-/
import W19PhysicalRecordTable
import W19PredictedHeader
namespace W19MaskedOwnerTree
open W19PredictedHeader W19PhysicalRecordTable W19MarkedCuts W19ShapeCodec

structure Kids (A : Type) where
  first : A
  rest : List A

def Kids.items {A} (x : Kids A) : List A := x.first :: x.rest

abbrev Block := Kids HeaderReader
abbrev Group := Kids Block
abbrev Tree := List Group

def merge : HeaderReader → HeaderReader → HeaderReader
  | .first,.first => .first
  | .second,.second => .second
  | _,_ => .both

private theorem mergeReads (x y : HeaderReader) (b : Bool) :
    (merge x y).reads b = (x.reads b || y.reads b) := by
  cases x <;> cases y <;> cases b <;> rfl

def parent {A} (mark : A → HeaderReader) (x : Kids A) : HeaderReader :=
  x.rest.foldr (fun a r => merge (mark a) r) (mark x.first)

theorem parentReads {A} (mark : A → HeaderReader) (x : Kids A) (b : Bool) :
    (parent mark x).reads b = x.items.any (fun a => (mark a).reads b) := by
  obtain ⟨a,as⟩ := x
  change HeaderReader.reads (as.foldr (fun v r => merge (mark v) r) (mark a)) b = (a::as).any _
  induction as with
  | nil => simp [HeaderReader.reads]
  | cons y ys ih =>
    simp only [List.foldr_cons,mergeReads,ih,List.any_cons]
    cases (mark y).reads b <;> cases (mark a).reads b <;> rfl

def blockTag (x : Block) := parent id x
def groupTag (x : Group) := parent blockTag x
def blockCount (b : Bool) (x : Block) := headerCount b x.items
def groupTable (b : Bool) (x : Group) : List ℕ :=
  (x.items.filter (fun v => (blockTag v).reads b)).map (blockCount b)
def table (b : Bool) (tree : Tree) : Table :=
  (tree.filter (fun v => (groupTag v).reads b)).map (groupTable b)

theorem countPos (b : Bool) (xs : List HeaderReader) :
    0 < headerCount b xs ↔ xs.any (fun r => r.reads b)=true := by
  simp only [headerCount,List.length_pos_iff,List.any_eq_true]
  constructor
  · intro ne
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨r,(List.mem_filter.mp hr).1,(List.mem_filter.mp hr).2⟩
  · rintro ⟨r,hr,hb⟩ eq
    have mem : r∈xs.filter (fun t => t.reads b) := List.mem_filter.mpr ⟨hr,hb⟩
    rw [eq] at mem
    exact List.not_mem_nil mem

theorem countMap {A} (b : Bool) (mark : A → HeaderReader) (xs : List A) :
    headerCount b (xs.map mark)=(xs.filter (fun v => (mark v).reads b)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [headerCount,List.map_cons,List.filter_cons] at ih ⊢
    cases (mark x).reads b <;> simp [ih]

theorem blockPos (b : Bool) (x : Block) : 0<blockCount b x ↔ (blockTag x).reads b=true := by
  rw [blockCount,countPos,blockTag,parentReads]
  rfl

theorem groupCount (b : Bool) (x : Group) :
    headerCount b (x.items.map blockTag) = (groupTable b x).length := by
  rw [countMap,groupTable,List.length_map]

theorem rootCount (b : Bool) (xs : Tree) :
    headerCount b (xs.map groupTag)=(table b xs).length := by
  rw [countMap,table,List.length_map]

theorem groupPos (b : Bool) (x : Group) :
    0<(groupTable b x).length ↔ (groupTag x).reads b=true := by
  rw [← groupCount,countPos,groupTag,parentReads,List.any_map]
  rfl

theorem positive (b : Bool) (xs : Tree) : Positive (table b xs) := by
  intro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
  refine ⟨List.length_pos_iff.mp ((groupPos b v).2 (List.mem_filter.mp hv).2),?_⟩
  intro n hn
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
  exact (blockPos b w).2 (List.mem_filter.mp hw).2

/-- Headers carry the full sequence of physical child masks. A reader
always hears the actual root quota, even when that quota is zero. -/
inductive Token where
  | root (children : List HeaderReader)
  | branch (tag : HeaderReader) (children : List HeaderReader)
  | leaf (tag : HeaderReader)

def hear (b : Bool) : Token → List Event
  | .root xs => [.architect (headerCount b xs)]
  | .branch r xs => if r.reads b then [.architect (headerCount b xs-1)] else []
  | .leaf r => if r.reads b then [.cut] else []

def blockTokens (x : Block) := Token.branch (blockTag x) x.items :: x.items.map Token.leaf
def groupTokens (x : Group) := Token.branch (groupTag x) (x.items.map blockTag) :: x.items.flatMap blockTokens
def tokens (t : Tree) := Token.root (t.map groupTag) :: t.flatMap groupTokens

def blockCode (n : ℕ) : List Event := .architect (n-1) :: List.replicate n .cut
def groupCode (g : List ℕ) : List Event := .architect (g.length-1) :: g.flatMap blockCode
def code (t : Table) : List Event := .architect t.length :: t.flatMap groupCode

private theorem filterEmit {A B} (p : A → Bool) (F : A → List B) (xs : List A) :
    xs.flatMap (fun x => if p x then F x else []) = (xs.filter p).flatMap F := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e,ih]

private theorem leaves (b : Bool) (xs : List HeaderReader) :
    (xs.map Token.leaf).flatMap (hear b)=List.replicate (headerCount b xs) .cut := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : x.reads b <;> simp [hear,headerCount,e,List.replicate_succ] at ih ⊢ <;> exact ih

theorem blockControl (b : Bool) (x : Block) :
    (blockTokens x).flatMap (hear b) = if (blockTag x).reads b then blockCode (blockCount b x) else [] := by
  simp only [blockTokens,List.flatMap_cons,hear,leaves]
  cases e : (blockTag x).reads b with
  | true => rfl
  | false =>
    have z : blockCount b x=0 := Nat.eq_zero_of_not_pos fun lt => Bool.noConfusion (((blockPos b x).1 lt).symm.trans e)
    simpa [blockCount] using z

theorem groupControl (b : Bool) (x : Group) :
    (groupTokens x).flatMap (hear b) = if (groupTag x).reads b then groupCode (groupTable b x) else [] := by
  simp only [groupTokens,List.flatMap_cons,hear,List.flatMap_assoc,blockControl,groupCount,filterEmit]
  have e : (x.items.filter (fun v => (blockTag v).reads b)).flatMap (fun v => blockCode (blockCount b v)) =
    (groupTable b x).flatMap blockCode := by rw [groupTable,List.flatMap_map]
  rw [e]
  cases h : (groupTag x).reads b with
  | true => rfl
  | false =>
    have z : groupTable b x=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos
      (fun lt => Bool.noConfusion (((groupPos b x).1 lt).symm.trans h)))
    simp [z]

/-- The statement includes the order of every projected header and cut,
so it also determines both observable prefix counts at every control event. -/
theorem projectedControl (b : Bool) (t : Tree) :
    (tokens t).flatMap (hear b)=code (table b t) := by
  simp only [tokens,List.flatMap_cons,hear,List.flatMap_assoc,groupControl,rootCount,filterEmit,
    code,table,List.flatMap_map]
  rfl

theorem projectedDigits (b : Bool) (t : Tree) :
    ((tokens t).flatMap (hear b)).filterMap countEvent=digits (table b t) := by
  have bl (n : ℕ) : (blockCode n).filterMap countEvent=[n-1] := by
    simp [blockCode,countEvent,List.filterMap_replicate]
  have gr (g : List ℕ) : (groupCode g).filterMap countEvent = (g.length-1) :: g.map (fun n => n-1) := by
    simp only [groupCode,List.filterMap_cons,countEvent,List.filterMap_flatMap,bl]
    simp
    induction g with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons (x-1)) ih
  rw [projectedControl]
  simp [code,digits,countEvent,List.filterMap_flatMap,gr]

theorem projectedCuts (b : Bool) (t : Tree) :
    ((tokens t).flatMap (hear b)).count .cut=leafCount (table b t) := by
  have bl (n : ℕ) : (blockCode n).count .cut=n := by simp [blockCode]
  have gr (g : List ℕ) : (groupCode g).count .cut=g.sum := by
    simp [groupCode,List.count_flatMap,Function.comp_def,bl]
  rw [projectedControl]
  simp [code,leafCount,List.count_flatMap,Function.comp_def,gr,List.sum_flatten]
end W19MaskedOwnerTree
