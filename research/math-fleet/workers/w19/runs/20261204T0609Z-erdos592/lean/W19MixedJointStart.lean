/- SPDX-License-Identifier: Apache-2.0
Expose the actual pre-header state at the first non-unary A split.
Its two equal disclosed quotas permit either the separated-final mask or
a common initial and final mark with separated exclusive interiors.
Only the latter initializes the frozen-A / live B,C turn configuration.
-/
import W19MixedFirstSplit
import W19MixedInsideBCOpening
namespace W19MixedJointStart
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19ControlShape
  W19MarkedCuts W19CausalCursor W19PredictedHeader W19NestedFirstCut W19LimitStagePairs W19OmegaRows
  W19MixedUnaryInside W19LateCursorStack W19StackSeam W19OutsideMiddle W19OutsidePivot W19ObservedFrontier W19BalancedFrontier
  W19MixedFirstSplit W19MixedInsideBCOpening
noncomputable section

def interior (n : ℕ) : List HeaderReader :=
  List.replicate n .second ++ List.replicate n .first ++ [.both]

theorem jointCounts (b : Bool) (n : ℕ) : headerCount b (.both::interior n)=n+2 := by
  cases b <;> simp [interior,headerCount,HeaderReader.reads]

def Preheader {H} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (j : Value H→Carrier)
    {d : ℕ} (k : Stack H d) :=
  ∃ (e n : ℕ) (u : Stack H (e+1)) (a : ℕ), e+1≤d ∧ UnaryFrames k u ∧
    (∀ rs∈pending u,rs=[]) ∧ ∀ b,live G f j ((node (n+2) (sub e)).bind (render u b)) a

/-- Locate the same first branching depth before laying down any of the
disclosed header coordinates. All intervening frames have one shared child. -/
theorem find {H} (G : SimpleGraph Carrier) (free : G.CliqueFree 3) (f : ℕ→ℕ)
    (hf : StrictMono f) (floor : ℕ) (win : PairTurn f (mixedPay G) true rootChoice rootChoice floor)
    (j : Value H→Carrier) (d : ℕ) (k : Stack H d) (em : ∀ rs∈pending k,rs=[])
    (a : ℕ) (w : live G f j ((sub d true).bind (render k false)) a) : Preheader G f j k := by
  let L := live G f j
  have bs : BuilderStep f L := leftTurnBuilder f (atVertex G j) (fun h=>h.1) rootChoice
  induction d generalizing a with
  | zero =>
    have builder : L (.builder fun n=>.cut (render k false n)) a := w
    obtain ⟨i,wi⟩ := (bs _ _ builder).exists
    exact (noPlainHandoff G free f hf floor win j _ ((exhausted k em _).2) _ wi).elim
  | succ d ih =>
    obtain ⟨q,hq⟩ := w
    have same : render k false=render k true := funext fun v=>(exhausted k em v).1
    have p : L ((node (q+1) (sub d)).bind (render k false)) a := hq
    have r : L ((node (q+1) (sub d)).bind (render k true)) a := same ▸ p
    cases q with
    | succ n => exact ⟨d,n,k,a,le_rfl,.here _,em,fun b=>by cases b <;> assumption⟩
    | zero =>
      obtain ⟨c,t,_,hp,hr⟩ := openHeader k [.both] f hf L L bs bs a a a p r
      obtain ⟨z,o,_,zp,_⟩ := c.split (sub d) (subFalsePlain d) f hf L L bs bs
        (render k false) (render k true) t t t hp hr
      let k' : Stack H d := .frame z k
      have emp : ∀ rs∈pending k',rs=[] := by simpa [k',pending] using em
      obtain ⟨e,n,u,t',dep,path,e',q'⟩ := ih k' emp (o.getD t) zp
      exact ⟨e,n,u,t',dep.trans (Nat.le_succ d),.step z path,e',q'⟩

/-- Descend a jointly chosen child while processing a common first
physical cut. Newly created sibling frames precede all original frames
in the pending stack. Every ordinal depth here is a finite owner depth. -/
theorem jointLeaf {H} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (hf : StrictMono f)
    (j : Value H→Carrier) (d : ℕ) (k : Stack H d) (a a' floor : ℕ)
    (p : live G f j ((sub d true).bind (render k false)) a)
    (q : live G f j ((sub d true).bind (render k true)) a') :
    ∃ (z : Mark H) (frames : List (List HeaderReader)),floor<z.value ∧
      pending z.stack=frames++pending k ∧
      ∀ b,PairTurn f (atVertex G j) false (z.view b) rootChoice z.value := by
  let L := live G f j
  have bs : BuilderStep f L := leftTurnBuilder f (atVertex G j) (fun h=>h.1) rootChoice
  induction d generalizing a a' floor with
  | zero =>
    obtain ⟨t,hi,hp,hq⟩ := leafStep k .both f hf L L bs bs a a' floor p q
    exact ⟨⟨k,t⟩,[],hi,rfl,fun b=>by cases b <;> assumption⟩
  | succ d ih =>
    obtain ⟨l,hl⟩ := p
    obtain ⟨r,hr⟩ := q
    let rs := List.replicate r HeaderReader.second ++ List.replicate l HeaderReader.first
    have c0 : headerCount false (.both::rs)=l+1 := by simp [rs,headerCount,HeaderReader.reads]
    have c1 : headerCount true (.both::rs)=r+1 := by simp [rs,headerCount,HeaderReader.reads]
    obtain ⟨c,t,hi,pl,pr⟩ := openHeader k (.both::rs) f hf L L bs bs a a' floor
      (c0.symm ▸ hl) (c1.symm ▸ hr)
    obtain ⟨u,o,eq,bound,wp,wq⟩ := enter c k f hf L L bs bs t t t pl pr
    obtain ⟨z,fr,hz,form,wins⟩ := ih u _ _ (o.getD t) wp wq
    have low : t≤o.getD t := by cases o with
      | none => exact le_rfl
      | some v => exact (bound v rfl).le
    exact ⟨z,fr++[rs],(hi.trans_le low).trans hz,by rw [form,eq]; simp,wins⟩

private theorem visibleDepth (d : ℕ) {fs : List (List HeaderReader)} {b : Bool}
    (has : ∃ r∈fs.flatten,r.reads b=true) : sideDepth d b fs≠none := by
  induction fs generalizing d with
  | nil => simp at has
  | cons w ws ih =>
    simp only [sideDepth]
    split <;> rename_i hit
    · simp
    · apply ih
      obtain ⟨r,hm,read⟩ := has
      rcases List.mem_append.mp hm with here|later
      · exact (hit (List.any_eq_true.mpr ⟨r,here,read⟩)).elim
      · exact ⟨r,later,read⟩

private theorem noDepth (s : List Event) (h : s.count .cut=0) : firstDepth s=none := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    cases e with
    | architect _ => simp [firstDepth,ih (by simpa using h)]
    | builder _ => exact ih (by simpa using h)
    | cut => simp at h

theorem pendingMandatory {H} (z : Mark H) (b : Bool)
    (has : ∃ r∈(pending z.stack).flatten,r.reads b=true) : Mandatory (z.view b) := by
  intro s x read sorted
  by_contra! h
  exact visibleDepth 0 has ((actualObservation z.stack b z.value read sorted).symm.trans (noDepth s (by omega)))

/-- The common-first allocation returns a true stacked physical A value
with the exact split frame still present. The final marked sibling forces
both residuals to have another cut. -/
theorem fromHeader {H} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (hf : StrictMono f)
    (j : Value H→Carrier) (e n : ℕ) (u : Stack H (e+1)) (a late : ℕ)
    (w : ∀ b,live G f j ((node (n+2) (sub e)).bind (render u b)) a) :
    ∃ (z : Mark H) (fr : List (List HeaderReader)),late<z.value ∧
      pending z.stack=fr++interior n::pending u ∧ (∀ b,Mandatory (z.view b)) ∧
      ∀ b,PairTurn f (atVertex G j) false (z.view b) rootChoice z.value := by
  let L := live G f j
  have bs : BuilderStep f L := leftTurnBuilder f (atVertex G j) (fun h=>h.1) rootChoice
  obtain ⟨c,t,hi,wp,wq⟩ := openHeader u (.both::interior n) f hf L L bs bs a a late
    (by rw [jointCounts]; exact w false) (by rw [jointCounts]; exact w true)
  obtain ⟨k,o,eq,bound,p,q⟩ := enter c u f hf L L bs bs t t t wp wq
  obtain ⟨z,fr,hz,form,wins⟩ := jointLeaf G f hf j e k _ _ (o.getD t) p q
  have low : t≤o.getD t := by cases o with
    | none => exact le_rfl
    | some v => exact (bound v rfl).le
  refine ⟨z,fr,(hi.trans_le low).trans hz,by rw [form,eq],?_,wins⟩
  intro b
  have mem : HeaderReader.both ∈(pending z.stack).flatten := List.mem_flatten.mpr
    ⟨interior n,by rw [form,eq]; simp,by simp [interior]⟩
  intro s x hr hs
  exact pendingMandatory z b ⟨.both,mem,by cases b <;> rfl⟩ hr hs

/-- For every sufficiently late A height in the original mixed graph
game, execute the first B/C alternation with A's concrete stack frozen.
The retained cursor still records the numerical A prefix and split frame. -/
theorem mixedRoot {G : SimpleGraph Carrier} (free : G.CliqueFree 3) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (base : PairTurn f (mixedPay G) true rootChoice rootChoice floor) :
    ∀ᶠ i in atTop,∀ late,∃ (e n : ℕ) (u : Stack (f i+1) (e+1)) (z : Mark (f i+1))
      (fr : List (List HeaderReader)),UnaryFrames .root u ∧ late<z.value ∧
      pending z.stack=fr++interior n::pending u ∧ (∀ b,Mandatory (z.view b)) ∧
      Reached G f (pack (f i)) (z.view false) (z.view true) z.value := by
  have child := leftTurnBuilder f (mixedPay G) (fun h=>h.1) rootChoice _ floor base
  apply child.mono
  intro i wi late
  let d := f i
  have op : live G f (pack d) (root d) d := (W19MixedRootOpening.mapLeft ..).mpr wi
  obtain ⟨q,hq⟩ := op
  cases q with
  | zero => exact (noPlainOpening f _ (fun h=>h.1) (fun _ _ _ h=>h.2)
      _ (subFalsePlain (d+1)) d hq).elim
  | succ n =>
    let k : Stack (d+1) (d+1) := .root
    have marked : live G f (pack d) ((sub (d+1) true).bind (render k false)) d := by
      change live G f (pack d) ((sub (d+1) true).bind done) d
      rw [W19OutsideRoot.bindDone]
      exact ⟨n,hq⟩
    obtain ⟨e,m,u,a,_,path,_,wn⟩ := find G free f hf floor base _ (d+1) k (by simp [k,pending]) d marked
    obtain ⟨z,fr,lt,form,must,wins⟩ := fromHeader G f hf _ e m u a late wn
    exact ⟨e,m,u,z,fr,path,lt,form,must,opening G f hf _ _ _ (must false) z.value z.value
      floor z.value (wins false) (wins true) base⟩

end
end W19MixedJointStart
