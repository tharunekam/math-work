/- SPDX-License-Identifier: Apache-2.0
Read the least pending marked-child depth exactly from either owner's
genuine remaining event trace: count Architect numbers up to its next cut,
ignoring all actual Builder filler, and return none if no cut remains.
-/
import W19BalancedFrontier
import W19ControlShape
namespace W19ObservedFrontier
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader W19MarkedCuts W19CausalCursor
  W19ControlShape W19LateCursorStack W19BalancedFrontier
private theorem splitRead {A B : Type} (p : Script A) (k : A → Script B)
    {s : List Event} {y : B} (h : Reads (p.bind k) s y) :
    ∃ x u v, Reads p u x ∧ Reads (k x) v y ∧ s = u ++ v := by
  induction p generalizing s with
  | done x => exact ⟨x,[],s,.done x,h,rfl⟩
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih _ h
      exact ⟨x,_,v,.architect hu,hv,rfl⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih _ h
      exact ⟨x,_,v,.builder hu,hv,rfl⟩
  | cut p ih =>
    cases h with
    | cut h =>
      obtain ⟨x,u,v,hu,hv,rfl⟩ := ih h
      exact ⟨x,_,v,.cut hu,hv,rfl⟩

private theorem separateSorted (u v : List Event)
    (h : (0 :: (u++v).filterMap Event.number).Pairwise (· < ·)) :
    (0 :: u.filterMap Event.number).Pairwise (· < ·) ∧
    (0 :: v.filterMap Event.number).Pairwise (· < ·) := by
  rw [List.filterMap_append] at h
  exact ⟨h.sublist ((List.sublist_append_left _ _).cons_cons 0),
    h.sublist ((List.sublist_append_right _ _).cons_cons 0)⟩


def firstDepth : List Event → Option ℕ
  | [] => none
  | .cut :: _ => some 0
  | .builder _ :: xs => firstDepth xs
  | .architect _ :: xs => (firstDepth xs).map Nat.succ

private theorem filtered (xs suffix : List Event) :
    firstDepth (xs.filter keepControl ++ suffix)= firstDepth (xs ++ suffix) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | cut => rfl
    | architect n => exact congrArg (Option.map Nat.succ) ih
    | builder n => exact ih

private theorem codeFirst (d : ℕ) (x : Shape d) (non : NonemptyNodes d x) (suffix : List Event) :
    firstDepth (code d x ++ suffix)=some d := by
  induction d generalizing suffix with
  | zero => rfl
  | succ d ih =>
    obtain ⟨z,zs,e⟩ := List.exists_cons_of_ne_nil non.1
    subst x
    change (firstDepth ((code d z ++ zs.flatMap (code d)) ++ suffix)).map Nat.succ=_
    rw [List.append_assoc,ih z (non.2 z List.mem_cons_self)]
    rfl

theorem markedFirst (d : ℕ) {xs x} (hr : Reads (sub d true) xs x)
    (hs : (0::xs.filterMap Event.number).Pairwise (· < ·)) (suffix : List Event) :
    firstDepth (xs++suffix)=some d := by
  obtain ⟨shape,good,h⟩ := actualMarkedControl d hr hs
  rw [← filtered xs suffix,h]
  exact codeFirst d shape good suffix

private theorem plainFirst {A : Type} (p : Script A) (hp : Plain p) {xs x}
    (h : Reads p xs x) (suffix : List Event) : firstDepth (xs++suffix)=firstDepth suffix := by
  induction h with
  | done => rfl
  | cut | architect => exact hp.elim
  | builder _ ih => exact ih (hp _)

private theorem childrenFirst (d : ℕ) (ms : List ℕ) (n start : ℕ) {xs : List Event}
    {v : Tuple (Value d) n} (r : Reads (children (fun i => sub d (decide (i∈ms))) n start) xs v)
    (hs : (0::xs.filterMap Event.number).Pairwise (·<·)) (suffix : List Event) :
    firstDepth (xs++suffix)=if (List.range' start n).any (fun i => decide (i∈ms)) then some d else firstDepth suffix := by
  induction n generalizing start xs suffix with
  | zero => cases r; rfl
  | succ n ih =>
    obtain ⟨x,u,w,hu,hw,rfl⟩ := splitRead _ _ r
    obtain ⟨_,l,t,hl,ht,rfl⟩ := splitRead _ _ hw
    cases ht
    have su := (separateSorted _ _ hs).1
    have sl := (separateSorted _ _ (separateSorted _ _ hs).2).1
    simp only [List.append_nil] at sl ⊢
    by_cases mark : start∈ms
    · rw [List.append_assoc]
      simp only [mark,decide_true] at hu
      rw [markedFirst d hu su]
      simp [List.range'_succ,mark]
    · rw [List.append_assoc]
      simp only [mark,decide_false] at hu
      rw [plainFirst _ (subFalsePlain d) hu,ih _ hl sl]
      have eq : (List.range' start (n+1)).any (fun i => decide (i∈ms)) = (List.range' (start+1) n).any (fun i => decide (i∈ms)) := by
        rw [List.range'_succ,List.any_cons]
        simp only [mark,decide_false,Bool.false_or]
      rw [eq]

private theorem rangeHit {A V : Type} {rs} (c : NodeCursor A V rs) (b : Bool) :
    (List.range' c.start c.len).any (fun i => decide (i∈headerIndices b c.marks))=
      rs.any (fun r => r.reads b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨p,hp,_⟩ := List.mem_map.mp hi
    obtain ⟨hm,hr⟩ := List.mem_filter.mp hp
    exact ⟨p.1,c.roles ▸ List.mem_map_of_mem hm,hr⟩
  · rintro ⟨r,hr,hb⟩
    rw [← c.roles] at hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have val : p.2∈c.marks.map Prod.snd := List.mem_map_of_mem hp
    have lo := c.lower _ val
    have hi := (List.pairwise_append.mp c.ordered).2.2 _ val (c.start+c.len) List.mem_cons_self
    exact ⟨p.2,List.mem_range'_1.mpr ⟨lo,hi⟩,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,hb⟩,rfl⟩⟩

/-- This is an observation on an individual completed original script
history; it makes no reference to an external selector or to the other
incident pair. In particular it is constant over all genuine strictly
increasing completions of the already opened side. -/
theorem actualObservation {H d : ℕ} (k : Stack H d) (b : Bool) (x : Value d) {s : List Event} {v : Value H}
    (hr : Reads (render k b x) s v) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    firstDepth s = sideDepth d b (pending k) := by
  induction k generalizing s with
  | root => cases hr; rfl
  | @frame j rs c up ih =>
    obtain ⟨ys,u,w,hu,hw,rfl⟩ := splitRead _ _ hr
    rw [childrenFirst j (headerIndices b c.marks) c.len c.start hu (separateSorted _ _ hs).1 w,rangeHit c b,
      ih _ hw (separateSorted _ _ hs).2]
    rfl

theorem stackLength {H d : ℕ} (k : Stack H d) : d+(pending k).length=H := by
  induction k with
  | root => simp [pending]
  | frame c up ih => simp only [pending,List.length_cons]; omega

private theorem sideDepth_lt (d : ℕ) (b : Bool) (fs : List (List HeaderReader)) {j}
    (h : sideDepth d b fs=some j) : j<d+fs.length := by
  induction fs generalizing d with
  | nil => contradiction
  | cons w fs ih =>
    simp only [sideDepth] at h
    split at h
    · cases h; simp
    · have := ih (d+1) h; simp only [List.length_cons]; omega

/-- The observable takes at most H+1 values even when the actual tree,
remaining quotas, and chronological word lengths are unbounded. -/
theorem boundedObservation {H d : ℕ} (k : Stack H d) (b : Bool) (x : Value d) {s v j}
    (hr : Reads (render k b x) s v) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·))
    (h : firstDepth s=some j) : j<H := by
  rw [actualObservation k b x hr hs] at h
  simpa only [stackLength] using sideDepth_lt d b (pending k) h
end W19ObservedFrontier
