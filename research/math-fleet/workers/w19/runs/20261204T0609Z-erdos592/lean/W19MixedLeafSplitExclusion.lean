/- SPDX-License-Identifier: Apache-2.0
Unconditional exclusion of a first branching A header whose children
are leaves. The arity coordinate is separate from all genuine marked
indices. Choosing a common first mark and distinct exclusive suffixes
realizes the well-founded one-sided closure on the full physical stack.
-/
import W19MixedACClosure
namespace W19MixedLeafSplitExclusion
open Filter W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19MarkedCuts W19PredictedHeader
  W19NestedFirstCut W19LateCursorStack W19OutsideMiddle W19OutsidePivot W19MixedFirstSplit
  W19MixedJointStart W19MixedInsideBCOpening W19MixedUnaryInside W19LimitStagePairs W19OmegaRows
  W19ControlShape W19GamePrediction
noncomputable section

def stages (n : ℕ) : List HeaderReader :=
  List.replicate (n+1) .second ++ List.replicate (n+1) .first

theorem counts (b : Bool) (n : ℕ) : headerCount b (.both::stages n)=n+2 := by
  cases b <;> simp [stages,headerCount,HeaderReader.reads]

/-- From exactly the original two live observations of the disclosed
leaf-child header one obtains a triangle. All higher frames are the
exhausted frames of the genuine first-branching descent. -/
theorem noLeafHeader {H} (G : SimpleGraph Carrier) (free : G.CliqueFree 3) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (bc : PairTurn f (mixedPay G) true rootChoice rootChoice floor)
    (j : Value H→Carrier) (u : Stack H 1) (empty : ∀ rs∈pending u,rs=[]) (n a : ℕ)
    (w : ∀ b,live G f j ((node (n+2) (sub 0)).bind (render u b)) a) : False := by
  let L := live G f j
  have bs : BuilderStep f L := leftTurnBuilder f _ (fun h=>h.1) rootChoice
  obtain ⟨c,t,_,p,q⟩ := openHeader u (.both::stages n) f hf L L bs bs a a (max a floor)
    (by rw [counts]; exact w false) (by rw [counts]; exact w true)
  obtain ⟨k,o,eq,_,l,r⟩ := enter c u f hf L L bs bs t t t p q
  obtain ⟨v,_,ab,ac⟩ := leafStep k .both f hf L L bs bs (o.getD t) (o.getD t) (o.getD t) l r
  let z : Mark H := ⟨k,v⟩
  have outer : (pending u).flatten=[] := List.flatten_eq_nil_iff.mpr empty
  have form : (pending z.stack).flatten=stages n := by simp [z,eq,outer]
  have must : Mandatory (z.view false) := by
    intro s val read sorted
    exact pendingMandatory z false ⟨.first,by simp [form,stages],rfl⟩ read sorted
  have phase : W19MixedACPhase.Phase (pending z.stack).flatten := ⟨n+1,n+1,form⟩
  exact W19MixedACClosure.noReached G free f hf j z phase v (opening G f hf j _ _ must v v floor v ab ac bc)

/-- Every actual initial height at which the original root opens
eventually has a first branching strictly above the leaf-child header. -/
theorem aboveLeaf {G : SimpleGraph Carrier} (free : G.CliqueFree 3) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (base : PairTurn f (mixedPay G) true rootChoice rootChoice floor) :
    ∀ᶠ i in atTop,∃ (e n : ℕ) (u : Stack (f i+1) (e+1)) (a : ℕ),0<e ∧ e+1≤f i+1 ∧
      UnaryFrames .root u ∧ (∀ rs∈pending u,rs=[]) ∧
      ∀ b,live G f (pack (f i)) ((node (n+2) (sub e)).bind (render u b)) a := by
  have init := leftTurnBuilder f (mixedPay G) (fun h=>h.1) rootChoice _ floor base
  apply init.mono
  intro i wi
  let d := f i
  have opened : live G f (pack d) (root d) d := (W19MixedRootOpening.mapLeft ..).mpr wi
  obtain ⟨q,hq⟩ := opened
  cases q with
  | zero => exact (noPlainOpening f _ (fun h=>h.1) (fun _ _ _ h=>h.2) _ (subFalsePlain (d+1)) d hq).elim
  | succ n =>
    let k : Stack (d+1) (d+1) := .root
    have marked : live G f (pack d) ((sub (d+1) true).bind (render k false)) d := by
      change live G f (pack d) ((sub (d+1) true).bind done) d
      rw [W19OutsideRoot.bindDone]
      exact ⟨n,hq⟩
    obtain ⟨e,m,u,a,depth,path,empty,both⟩ := find G free f hf floor base _ (d+1) k (by simp [k,pending]) d marked
    cases e with
    | zero => exact (noLeafHeader G free f hf floor base _ u empty m a both).elim
    | succ e => exact ⟨e+1,m,u,a,Nat.zero_lt_succ _,depth,path,empty,both⟩

end
end W19MixedLeafSplitExclusion
