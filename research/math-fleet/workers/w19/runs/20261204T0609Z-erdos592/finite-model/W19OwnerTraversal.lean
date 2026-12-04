/- SPDX-License-Identifier: Apache-2.0
Compile an arbitrary finite height-three physical owner's chronological
leaf stream to existing checked exact-emission commands.
-/
import W19MaskedRouteReplay
namespace W19OwnerTraversal
open W19PredictedHeader W19MarkedCuts W19MaskedOwnerTree W19MaskedRouteReplay W19RecordedRoute
  W19ExactInstruction W19ExactEmissions W19GlobalTurns W19LateCursorStack W19ShapeCodec
  W19PhysicalRecordTable

def bd (b : Bool) (x : Block) := entry ((blockTag x).reads b) (blockCount b x)
def gd (b : Bool) (x : Group) := entry ((groupTag x).reads b) (headerCount b (x.items.map blockTag))
  ++ x.items.flatMap (bd b)
def record (b : Bool) (t : Tree) := headerCount b (t.map groupTag) :: t.flatMap (gd b)

theorem record_eq (b : Bool) (t : Tree) : record b t=digits (table b t) := by
  have leaf (x : HeaderReader) : (hear b (.leaf x)).filterMap countEvent=[] := by
    cases e : x.reads b <;> simp [hear,countEvent,e]
  have block (x : Block) : (blockTokens x).flatMap (fun k => (hear b k).filterMap countEvent)=bd b x := by
    simp only [blockTokens,List.flatMap_cons,List.flatMap_map,leaf]
    cases h : (blockTag x).reads b <;> simp [bd,entry,hear,h,blockCount,countEvent]
  have group (x : Group) : (groupTokens x).flatMap (fun k => (hear b k).filterMap countEvent)=gd b x := by
    simp only [groupTokens,List.flatMap_cons,List.flatMap_assoc,block,gd]
    cases h : (groupTag x).reads b <;> simp [entry,hear,h,countEvent]
  rw [← projectedDigits,List.filterMap_flatMap]
  simp only [record,tokens,List.flatMap_cons,List.flatMap_assoc,group]
  rfl

structure Cursor where
  leaves : List HeaderReader
  blocks : List Block
  groups : Tree

def plans (c : Cursor) := [c.leaves,c.blocks.map blockTag,c.groups.map groupTag]
def suffix (b : Bool) (c : Cursor) := c.blocks.flatMap (bd b) ++ c.groups.flatMap (gd b)
def Fits (lp rp : List ℕ) (x : Opened) (c : Cursor) :=
  x.plans=plans c ∧ lp=x.l++suffix false c ∧ rp=x.r++suffix true c

structure Move where
  mask : HeaderReader
  cmd : Command
  dest : Cursor

def route (x : Group) : Route 2 0 :=
  .down (blockTag x.first) (x.rest.map blockTag) (.down x.first.first x.first.rest .stay)

def first (x : Group) (xs : Tree) : Move :=
  ⟨x.first.first,.fresh (groupTag x) (xs.map groupTag) (route x),⟨x.first.rest,x.rest,xs⟩⟩

def next : Cursor → Option Move
  | ⟨r::rs,bs,gs⟩ => some ⟨r,.again [],⟨rs,bs,gs⟩⟩
  | ⟨[],x::xs,gs⟩ => some ⟨x.first,.again [(x.first,x.rest)],⟨x.rest,xs,gs⟩⟩
  | ⟨[],[],g::gs⟩ => some ⟨g.first.first,.again [(blockTag g.first,g.rest.map blockTag),
      (g.first.first,g.first.rest)],⟨g.first.rest,g.rest,gs⟩⟩
  | ⟨[],[],[]⟩ => none

private theorem groupConsistent (x : Group) (b : Bool) : Consistent (route x) b (groupTag x) := by
  refine ⟨?_,(blockPos b x.first),trivial⟩
  have h := groupPos b x
  rw [← groupCount] at h
  exact h

private theorem groupWord (x : Group) (b : Bool) :
    gd b x = word (route x) b (groupTag x) ++ x.rest.flatMap (bd b) := by
  simp [gd,bd,word,route,Kids.items,blockCount,List.append_assoc]

theorem firstFires (x : Group) (xs : Tree) (lp rp : List ℕ)
    (hl : lp=record false (x::xs)) (hr : rp=record true (x::xs)) :
    ∃ out, fire none (first x xs).cmd (first x xs).mask lp rp=some out ∧ Fits lp rp out (first x xs).dest := by
  let c := (first x xs).dest
  have fullRecord (b : Bool) : record b (x::xs)=
      [headerCount b (groupTag x::xs.map groupTag)]++word (route x) b (groupTag x)++suffix b c := by
    simp [record,groupWord,suffix,c,first,List.append_assoc]
  have run := W19MaskedRouteReplay.fresh (groupTag x) (xs.map groupTag) (route x) lp rp
    (groupConsistent x) ⟨_,hl.trans (fullRecord false)⟩ ⟨_,hr.trans (fullRecord true)⟩
  exact ⟨_,run,rfl,hl.trans (fullRecord false),hr.trans (fullRecord true)⟩

private theorem againTo (lp rp : List ℕ) (x : Opened) (c dest : Cursor)
    (ok : Fits lp rp x c) (xs : Layers) (r : HeaderReader) (ps : W19PrefixLive.Plans)
    (found : seek 0 (plans c)=some (xs.length,r,ps))
    (valid : ∀ b,Consistent (ladder xs) b r)
    (ends : frames (ladder xs) ps=plans dest)
    (seg : ∀ b,suffix b c=word (ladder xs) b r++suffix b dest) :
    ∃ out, fire (some x) (.again xs) (lastTag (ladder xs) r) lp rp=some out ∧ Fits lp rp out dest := by
  have l : lp=x.l++word (ladder xs) false r++suffix false dest := by rw [ok.2.1,seg,List.append_assoc]
  have a : rp=x.r++word (ladder xs) true r++suffix true dest := by rw [ok.2.2,seg,List.append_assoc]
  have run := W19MaskedRouteReplay.again x xs r ps lp rp (ok.1 ▸ found) valid ⟨_,l⟩ ⟨_,a⟩
  exact ⟨_,run,ends,l,a⟩

theorem nextFires {m : Move} (lp rp : List ℕ) (x : Opened) (c : Cursor)
    (ok : Fits lp rp x c) (step : next c=some m) :
    ∃ out, fire (some x) m.cmd m.mask lp rp=some out ∧ Fits lp rp out m.dest := by
  obtain ⟨ls,bs,gs⟩ := c
  cases ls with
  | cons r rs =>
    obtain rfl := Option.some.inj step
    apply againTo lp rp x _ _ ok [] r [rs,bs.map blockTag,gs.map groupTag] rfl (by intro; trivial) rfl
    intro b
    rfl
  | nil =>
    cases bs with
    | cons v vs =>
      obtain rfl := Option.some.inj step
      apply againTo lp rp x _ _ ok [(v.first,v.rest)] (blockTag v) [vs.map blockTag,gs.map groupTag]
        rfl (fun b => ⟨blockPos b v,trivial⟩) rfl
      intro b
      simp [suffix,bd,word,ladder,blockCount,Kids.items,List.append_assoc]
    | nil =>
      cases gs with
      | nil => contradiction
      | cons y ys =>
        obtain rfl := Option.some.inj step
        apply againTo lp rp x _ _ ok [(blockTag y.first,y.rest.map blockTag),(y.first.first,y.first.rest)]
          (groupTag y) [ys.map groupTag] rfl (groupConsistent y) rfl
        intro b
        simpa [suffix,ladder,route,List.append_assoc] using congrArg (fun w => w++ys.flatMap (gd b)) (groupWord y b)

def leavesOf (t : Tree) : List HeaderReader := t.flatMap (fun g => g.items.flatMap Kids.items)
def remaining (c : Cursor) : List HeaderReader := c.leaves ++ c.blocks.flatMap Kids.items ++ leavesOf c.groups

theorem nextLeaves {c : Cursor} {m : Move} (step : next c=some m) :
    remaining c=m.mask::remaining m.dest := by
  obtain ⟨ls,bs,gs⟩ := c
  cases ls with
  | cons r rs => obtain rfl := Option.some.inj step; rfl
  | nil =>
    cases bs with
    | cons v vs => obtain rfl := Option.some.inj step; simp [remaining,Kids.items,List.append_assoc]
    | nil =>
      cases gs with
      | nil => contradiction
      | cons y ys =>
        obtain rfl := Option.some.inj step
        simp [remaining,leavesOf,Kids.items,List.append_assoc]

end W19OwnerTraversal
