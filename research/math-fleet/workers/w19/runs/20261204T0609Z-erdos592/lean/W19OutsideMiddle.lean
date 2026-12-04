/- SPDX-License-Identifier: Apache-2.0
Chronological marked siblings of the middle owner before and after its
unique joint leaf. The invariant runs through every open physical frame.
-/
import W19OutsideRoot

namespace W19OutsideMiddle
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19LateCursorStack W19NestedFirstCut W19OutsidePivot W19MarkedCuts W19BalancedFrontier
  W19ObservedFrontier

def Before (w : List HeaderReader) : Prop := ∃ n m, w=plan n m
def After (w : List HeaderReader) : Prop := ∃ m, w=List.replicate m .second

structure Mark (H : ℕ) where
  stack : Stack H 0
  value : ℕ

def Mark.view {H} (p : Mark H) (b : Bool) : Script (Value H) := render p.stack b p.value

theorem firstPrefix {w} (h : Before w) (n : ℕ) : Before (List.replicate n .first ++ w) := by
  obtain ⟨r,s,rfl⟩ := h
  exact ⟨n+r,s,by simp only [plan,List.replicate_add,List.append_assoc]⟩

theorem secondPrefix {w} (h : After w) (m : ℕ) : After (List.replicate m .second ++ w) := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨m+s,(List.replicate_add ..).symm⟩

theorem pivotPrefix {w} (h : After w) (n m : ℕ) : Before (plan n m ++ w) := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨n,m+s,by simp only [plan,List.replicate_add,List.append_assoc,List.cons_append]⟩

theorem silentAfter {H d} (s : Stack H d) (h : After (pending s).flatten) : Silent s false := by
  obtain ⟨m,hm⟩ := h
  intro rs hi r hr
  have mem : r ∈ (pending s).flatten := List.mem_flatten.mpr ⟨rs,hi,hr⟩
  rw [hm] at mem
  rw [(List.mem_replicate.mp mem).2]
  rfl

private theorem depthOfMark (d : ℕ) {fs : List (List HeaderReader)} {b : Bool}
    (has : ∃ r ∈ fs.flatten, r.reads b = true) : sideDepth d b fs ≠ none := by
  induction fs generalizing d with
  | nil => simp at has
  | cons w fs ih =>
    simp only [sideDepth]
    split <;> rename_i hit
    · simp
    · apply ih
      obtain ⟨r,mem,red⟩ := has
      rcases List.mem_append.mp mem with inW|inF
      · exact (hit (List.any_eq_true.mpr ⟨r,inW,red⟩)).elim
      · exact ⟨r,inF,red⟩

private theorem noDepthOfNoCuts (s : List Event) (h : s.count .cut=0) : firstDepth s=none := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    cases e with
    | architect n => simp [firstDepth,ih (by simpa using h)]
    | builder n => exact ih (by simpa using h)
    | cut => simp at h

/-- Every honest completion before the pivot still contains a first-view
cut, even if the first-only prefix has already been consumed. -/
theorem mandatoryBefore {H} (p : Mark H) (h : Before (pending p.stack).flatten) :
    Mandatory (p.view false) := by
  obtain ⟨n,m,hm⟩ := h
  have present : HeaderReader.both ∈ (pending p.stack).flatten := by simp [hm,plan]
  have depth := depthOfMark 0 (fs := pending p.stack) (b := false) ⟨.both,present,rfl⟩
  intro s x read sorted
  by_contra! zero
  have eq := actualObservation p.stack false p.value read sorted
  exact depth (eq.symm.trans (noDepthOfNoCuts s (by omega)))

/-- Locate the first marked subtree after any number of exhausted frames. -/
theorem seekHead (d : ℕ) (fs : List (List HeaderReader)) (r : HeaderReader) (ts : List HeaderReader)
    (eq : fs.flatten=r::ts) : ∃ j rest, seek d fs=some (j,r,rest) ∧ rest.flatten=ts := by
  induction fs generalizing d with
  | nil => contradiction
  | cons w ws ih =>
    cases w with
    | nil => exact ih (d+1) eq
    | cons t rs =>
      change t::(rs ++ ws.flatten)=r::ts at eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨d,rs::ws,rfl,rfl⟩

/-- A real first-only cut leaves a unique pivot ahead; a real joint cut
leaves the first projection exhausted. -/
def Hit {H} (L R : Script (Value H) → ℕ → Prop) (floor : ℕ) : Prop :=
  ∃ (p : Mark H) (joint : Bool), floor<p.value ∧
    (if joint then After else Before) (pending p.stack).flatten ∧
    L (.cut (p.view false)) p.value ∧ R (if joint then .cut (p.view true) else p.view true) p.value

theorem descendFirst {H} (f : ℕ → ℕ) (hf : StrictMono f) (L R : Script (Value H) → ℕ → Prop)
    (bl : BuilderStep f L) (br : BuilderStep f R) (al : ArchitectStep L) :
    ∀ d (s : Stack H d), Before (pending s).flatten → ∀ a b floor,
      L ((sub d true).bind (render s false)) a → R ((sub d false).bind (render s true)) b →
      Hit L R floor := by
  intro d
  induction d with
  | zero =>
    intro s phase a b floor hl hr
    obtain ⟨t,gt,l,r⟩ := leafStep s .first f hf L R bl br a b floor hl hr
    exact ⟨⟨s,t⟩,false,gt,phase,l,r⟩
  | succ d ih =>
    intro s phase a b floor hl hr
    have lang : L (.architect fun n => (node (n+1) (sub d)).bind (render s false)) a := hl
    obtain ⟨n,hn⟩ := al _ _ lang
    let tags := .first :: List.replicate n HeaderReader.first
    have leq : headerCount false tags=n+1 := by simp [tags,headerCount,HeaderReader.reads]
    have req : headerCount true tags=0 := by simp [tags,headerCount,HeaderReader.reads]
    obtain ⟨c,t,gt,l,r⟩ := openHeader s tags f hf L R bl br a b floor (leq.symm ▸ hn) (req.symm ▸ hr)
    obtain ⟨s',opt,hs,after,ls,rs⟩ := enter c s f hf L R bl br t t t l r
    have pre : Before (pending s').flatten := hs ▸ firstPrefix phase n
    obtain ⟨p,j,high,ok,left,right⟩ := ih s' pre _ _ (opt.getD t) ls rs
    have lower : t ≤ opt.getD t := by cases opt with
      | none => exact le_rfl
      | some i => exact (after i rfl).le
    exact ⟨p,j,(gt.trans_le lower).trans high,ok,left,right⟩

end W19OutsideMiddle
