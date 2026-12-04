/- SPDX-License-Identifier: Apache-2.0
Typed owner cursor for actual, multi-level prefix progression. After a
shared physical child, each open parent frame retains its remaining tag
list, numeric positions, finite tuple constructor, and outer frames.
-/
import W19CausalCursor
import W19MarkedCuts
namespace W19LateCursorStack
open Filter W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19MarkedCuts W19FinishTransfer W19CausalCursor

inductive Stack (H : ℕ) : ℕ → Type where
  | root : Stack H H
  | frame {d : ℕ} {rs : List HeaderReader}
      (c : NodeCursor (Value d) (Value d → Value (d+1)) rs)
      (up : Stack H (d+1)) : Stack H d

/-- Each surviving per-view script writes the very same previously
selected child into the same physical parent tuple, before continuing. -/
def render {H d : ℕ} (k : Stack H d) (b : Bool) (x : Value d) : Script (Value H) :=
  match k with
  | .root => .done x
  | .frame (d:=j) c up => c.run b (sub j) (fun f => render up b (f x))

def pending {H d : ℕ} (k : Stack H d) : List (List HeaderReader) :=
  match k with
  | .root => []
  | .frame (rs:=rs) _ up => rs::pending up

theorem transfer {H d : ℕ} (k : Stack H d) (f : ℕ → ℕ) (a b : Bool) :
    ∀ x, Transfers f (render k a x) (render k b x) := by
  induction k with
  | root => exact fun _ _ h => h
  | frame c _ ih => exact fun x => c.transfer f a b _ _ (fun g => ih (g x))

/-- Step into the next child of an already-opened shared parent; the
returned stack contains *all* unconsumed sibling masks explicitly. -/
theorem enter {H d : ℕ} {r : HeaderReader} {rs : List HeaderReader}
    (c : NodeCursor (Value d) (Value (d+1)) (r::rs)) (up : Stack H (d+1))
    (f : ℕ → ℕ) (hf : StrictMono f) (L R : Script (Value H) → ℕ → Prop)
    (sl : BuilderStep f L) (sr : BuilderStep f R) (a b floor : ℕ)
    (hl : L (c.run false (sub d) (render up false)) a)
    (hr : R (c.run true (sub d) (render up true)) b) :
    ∃ (k : Stack H d) (last : Option ℕ),
      pending k=rs::pending up ∧ (∀ n∈last, floor<n) ∧
      L ((sub d (r.reads false)).bind (render k false)) (last.getD a) ∧
      R ((sub d (r.reads true)).bind (render k true)) (last.getD b) := by
  obtain ⟨tail,opt,high,hp,hq⟩ :=
    c.split (sub d) (subFalsePlain d) f hf L R sl sr (render up false) (render up true)
      a b floor hl hr
  exact ⟨.frame tail up,opt,rfl,high,hp,hq⟩

/-- Fill precisely one shared child in the parent tuple constructor;
the actual stored index, interval, remaining marks, and arity do not move. -/
def focus {A V : Type} {rs : List HeaderReader} (c : NodeCursor A (A → V) rs) (x : A) :
    NodeCursor A V rs where
  start := c.start
  len := c.len
  put := fun ys => c.put ys x
  marks := c.marks
  roles := c.roles
  lower := c.lower
  ordered := c.ordered

theorem enter_sibling {H d : ℕ} {r : HeaderReader} {rs : List HeaderReader}
    (c : NodeCursor (Value d) (Value d → Value (d+1)) (r::rs)) (up : Stack H (d+1)) (x : Value d)
    (f : ℕ → ℕ) (hf : StrictMono f) (L R : Script (Value H) → ℕ → Prop)
    (sl : BuilderStep f L) (sr : BuilderStep f R) (a b floor : ℕ)
    (hl : L (render (.frame c up) false x) a) (hr : R (render (.frame c up) true x) b) :
    ∃ (k : Stack H d) (last : Option ℕ),
      pending k=rs::pending up ∧ (∀ n∈last, floor<n) ∧
      L ((sub d (r.reads false)).bind (render k false)) (last.getD a) ∧
      R ((sub d (r.reads true)).bind (render k true)) (last.getD b) :=
  enter (focus c x) up f hf L R sl sr a b floor hl hr

/-- Allocate a full typed header from exact present quota projections,
under its actual surrounding continuation. No further subsequence is
needed when no additional finite prediction is requested. -/
theorem openHeader {H d : ℕ} (up : Stack H (d+1)) (plan : List HeaderReader)
    (f : ℕ → ℕ) (hf : StrictMono f) (L R : Script (Value H) → ℕ → Prop)
    (sl : BuilderStep f L) (sr : BuilderStep f R) (a b floor : ℕ)
    (hl : L ((node (headerCount false plan) (sub d)).bind (render up false)) a)
    (hr : R ((node (headerCount true plan) (sub d)).bind (render up true)) b) :
    ∃ (c : NodeCursor (Value d) (Value (d+1)) plan) (total : ℕ), floor<total ∧
      L (c.run false (sub d) (render up false)) total ∧
      R (c.run true (sub d) (render up true)) total := by
  obtain ⟨xs,total,roles,ord,hp,hq⟩ := synchronizeNodes f hf plan (sub d) (sub d)
    (fun p => L (p.bind (render up false))) (fun p => R (p.bind (render up true)))
    (fun t n h => sl _ n h) (fun t n h => sr _ n h) a b floor hl hr
  subst plan
  refine ⟨NodeCursor.ofHeader xs total floor ord,total,(List.pairwise_cons.mp ord).1 _ (by simp),?_,?_⟩
  · exact (congrArg (fun q => L q total)
      (NodeCursor.runOfHeader xs total floor ord false (sub d) (render up false))).mpr hp
  · exact (congrArg (fun q => R q total)
      (NodeCursor.runOfHeader xs total floor ord true (sub d) (render up true))).mpr hq

/-- Close all remaining unmarked children of this physical node before
returning its shared value to the outer frame. No future positive child
is erased: the type of the frame enforces that its remaining plan is empty. -/
theorem climb {H d : ℕ}
    (c : NodeCursor (Value d) (Value d → Value (d+1)) []) (up : Stack H (d+1))
    (x : Value d) (f : ℕ → ℕ) (hf : StrictMono f) (L R : Script (Value H) → ℕ → Prop)
    (sl : BuilderStep f L) (sr : BuilderStep f R) (a b floor : ℕ)
    (hl : L (render (.frame c up) false x) a) (hr : R (render (.frame c up) true x) b) :
    ∃ (y : Value (d+1)) (last : Option ℕ), (∀ n∈last, floor<n) ∧
      L (render up false y) (last.getD a) ∧ R (render up true y) (last.getD b) := by
  obtain ⟨fn,opt,high,hp,hq⟩ := c.finish (sub d) (subFalsePlain d) f hf L R sl sr
    (fun g => render up false (g x)) (fun g => render up true (g x)) a b floor hl hr
  exact ⟨fn x,opt,high,hp,hq⟩

/-- Locate the next marked child before opening its descendants. Search
outward only through frames whose unconsumed plan is empty. -/
def seek (d : ℕ) : List (List HeaderReader) → Option (ℕ × HeaderReader × List (List HeaderReader))
  | [] => none
  | []::frames => seek (d+1) frames
  | (r::rs)::frames => some (d,r,rs::frames)

private theorem floor_le (floor : ℕ) (o : Option ℕ) (h : ∀ n∈o,floor<n) :
    floor≤o.getD floor := by cases o with
  | none => rfl
  | some v => exact (h v rfl).le

/-- Traverse arbitrarily many exhausted outer ancestors to the next marked
sibling, carrying its exact depth, two-reader tag and remaining address
stack. Every plain child actually plays in both incident residuals. -/
theorem next {H d : ℕ} (k : Stack H d) (x : Value d)
    (j : ℕ) (r : HeaderReader) (rest : List (List HeaderReader))
    (found : seek d (pending k)=some (j,r,rest))
    (f : ℕ → ℕ) (hf : StrictMono f) (L R : Script (Value H) → ℕ → Prop)
    (sl : BuilderStep f L) (sr : BuilderStep f R) (a b floor : ℕ)
    (hl : L (render k false x) a) (hr : R (render k true x) b) :
    ∃ (k' : Stack H j) (aa bb last : ℕ), pending k'=rest ∧ floor≤last ∧
      L ((sub j (r.reads false)).bind (render k' false)) aa ∧
      R ((sub j (r.reads true)).bind (render k' true)) bb := by
  induction k generalizing j r rest a b floor with
  | root => contradiction
  | @frame d rs c up ih =>
    cases rs with
    | nil =>
      obtain ⟨y,o,hi,hy,hz⟩ := climb c up x f hf L R sl sr a b floor hl hr
      obtain ⟨u,aa,bb,z,hu,hh,ha,hb⟩ := ih y j r rest found
        (o.getD a) (o.getD b) (o.getD floor) hy hz
      exact ⟨u,aa,bb,z,hu,(floor_le _ _ hi).trans hh,ha,hb⟩
    | cons v vs =>
      change some (d,v,vs::pending up)=some (j,r,rest) at found
      obtain ⟨hd,hs⟩ := Prod.mk.inj (Option.some.inj found)
      obtain ⟨hv,he⟩ := Prod.mk.inj hs
      subst j r rest
      obtain ⟨u,o,e,hi,ha,hb⟩ := enter_sibling c up x f hf L R sl sr a b floor hl hr
      exact ⟨u,o.getD a,o.getD b,o.getD floor,e,floor_le _ _ hi,ha,hb⟩

/-- Genuine numerical leaf move from a currently exposed leaf. The two
original views receive the same value and perform exactly their own cut.
All outer sibling positions remain in the returned scripts. -/
theorem leafStep {H : ℕ} (k : Stack H 0) (r : HeaderReader) (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script (Value H) → ℕ → Prop) (sl : BuilderStep f L) (sr : BuilderStep f R)
    (a b floor : ℕ) (hl : L ((leaf (r.reads false)).bind (render k false)) a)
    (hr : R ((leaf (r.reads true)).bind (render k true)) b) :
    ∃ n, floor<n ∧
      L (if r.reads false then .cut (render k false n) else render k false n) n ∧
      R (if r.reads true then .cut (render k true n) else render k true n) n := by
  have lf : ∀ᶠ i in atTop, L
      (if r.reads false then .cut (render k false (f i)) else render k false (f i)) (f i) := by
    cases r <;> exact sl _ a hl
  have rf : ∀ᶠ i in atTop, R
      (if r.reads true then .cut (render k true (f i)) else render k true (f i)) (f i) := by
    cases r <;> exact sr _ b hr
  have hi : ∀ᶠ i in atTop, floor<f i := (eventually_gt_atTop _).mono fun i h => h.trans_le (hf.id_le i)
  obtain ⟨i,high,lp,rp⟩ := (hi.and (lf.and rf)).exists
  exact ⟨f i,high,lp,rp⟩

end W19LateCursorStack
