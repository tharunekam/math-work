/- SPDX-License-Identifier: Apache-2.0
A unary outer quota isolates one true lower positive subtree. In an inside
win on a triangle-free mixed-height graph, both retained views of that
subtree must permit no cut-free increasing completion after its first cut.
The outer frame has no unconsumed mark. This statement follows the actual
dynamically allocated root header and inner marked child.
-/
import W19MixedInsidePlainWing
namespace W19MixedUnaryInside
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19ControlShape
  W19MarkedCuts W19WeaveTokens W19FinishTransfer W19CausalCursor W19PredictedHeader W19NestedFirstCut
  W19LimitStagePairs W19OmegaRows W19RememberedPlay W19MixedRootOpening W19MixedInsidePlainWing
  W19OutsidePivot W19LateCursorStack W19NoPlainFirstCut
noncomputable section

abbrev mixedPay (G : SimpleGraph Carrier) := W19OutsideGraph.wins G id true
abbrev atVertex {A : Type} (G : SimpleGraph Carrier) (j : A→Carrier) := mixedPay G ∘ bothMap j id

theorem noPlainOpening {A : Type} (f : ℕ→ℕ) (P : Option (A×Carrier×Bool)→Prop)
    (bad : ¬P none) (inside : Inside P) (p : Script A) (plain : Plain p) (a : ℕ) :
    ¬PairTurn f P true p rootChoice a := by
  intro win
  obtain ⟨x,y,b,l,r,s,ok,hl,_,w,_⟩ := completePairPosition f P bad p rootChoice a win
  have eq := W19ActualCutBalance.balance w
  have zero := plainNoCuts p plain hl
  simp [zero,inside x y b ok] at eq

theorem noPlainHandoff {A : Type} (G : SimpleGraph Carrier) (free : G.CliqueFree 3)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (base : PairTurn f (mixedPay G) true rootChoice rootChoice floor)
    (j : A→Carrier) (x : Script A) (plain : Plain x) (a : ℕ) :
    ¬PairTurn f (atVertex G j) false x rootChoice a := by
  intro w
  obtain ⟨u,v,z,_,p,q,r⟩ := close f hf (atVertex G j) (mixedPay G) (fun h => h.1) (fun h => h.1)
    (fun _ _ _ h => h.2) x plain a floor w base
  have e1 : G.Adj (j u) v := p.1
  have e2 : G.Adj (j u) z := q.1
  have e3 : G.Adj v z := r.1
  exact G.isIndepSet_neighborSet_of_triangleFree free _ e1 e2 e3.ne e3

theorem noOneCut {A : Type} (G : SimpleGraph Carrier) (free : G.CliqueFree 3)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (base : PairTurn f (mixedPay G) true rootChoice rootChoice floor)
    (j : A→Carrier) (x : Script A) (one : AtMostOne x) (a : ℕ) :
    ¬PairTurn f (atVertex G j) true x rootChoice a := by
  induction x generalizing a with
  | done u => exact noPlainOpening f (atVertex G j) (fun h => h.1) (fun _ _ _ h => h.2) (.done u) trivial a
  | cut p ih => exact noPlainHandoff G free f hf floor base j p one a
  | architect t ih =>
    rintro ⟨i,w⟩
    exact ih i (one i) a w
  | builder t ih =>
    intro w
    obtain ⟨i,wi⟩ := (leftTurnBuilder f (atVertex G j) (fun h => h.1) rootChoice t a w).exists
    exact ih (f i) (one _) _ wi

private theorem bindPlain {A B} (p : Script A) (k : A→Script B) (hp : Plain p)
    (hk : ∀ x,Plain (k x)) : Plain (p.bind k) := by
  induction p with
  | done x => exact hk x
  | architect | cut => exact hp.elim
  | builder t ih => exact fun n => ih n (hp n)

/-- Both incident games share the one selected root child and its first
cut. All further mandatory marks occur inside the retained child, because
both remaining outer scripts after that child are physically plain. -/
theorem unary {G : SimpleGraph Carrier} (free : G.CliqueFree 3) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (base : PairTurn f (mixedPay G) true rootChoice rootChoice floor) (d a late : ℕ)
    (live : PairTurn f (atVertex G (pack d)) true (node 1 (sub d)) rootChoice a) :
    ∃ (k : Stack (d+1) d) (inner : Bool→Script (Value d)) (last : ℕ), late<last ∧ pending k=[[]] ∧
      (∀ b,Mandatory (inner b)) ∧ (∀ b v,Plain (render k b v)) ∧
      (∀ b c,Transfers f (inner b) (inner c)) ∧
      ∀ b,PairTurn f (atVertex G (pack d)) false ((inner b).bind (render k b)) rootChoice last := by
  let L := fun p => PairTurn f (atVertex G (pack d)) true p rootChoice
  have bs : BuilderStep f L := leftTurnBuilder f _ (fun h => h.1) rootChoice
  have arch : ArchitectStep L := fun _ _ h => h
  let up : Stack (d+1) (d+1) := .root
  have start (b : Bool) : L ((node (headerCount b [.both]) (sub d)).bind (render up b)) a := by
    change L ((node (headerCount b [.both]) (sub d)).bind done) a
    have eq := congrArg (fun p : Script (Word (Value d)) => L p a) (W19OutsideRoot.bindDone (node 1 (sub d)))
    cases b <;> exact eq.mpr live
  obtain ⟨c,t,lt,sl,sr⟩ := openHeader up [.both] f hf L L bs bs a a late (start false) (start true)
  obtain ⟨k,opt,hk,high,el,er⟩ := enter c up f hf L L bs bs t t t sl sr
  have plain (b : Bool) : ∀ v,Plain (render k b v) := by
    apply W19OutsidePivot.plain_of_silent
    intro rs hrs j hj
    change pending k=[[]] at hk
    rw [hk] at hrs
    obtain rfl := List.mem_singleton.mp hrs
    contradiction
  have more : late<opt.getD t := by
    cases opt with
    | none => exact lt
    | some v => exact lt.trans (high v rfl)
  obtain ⟨inner,last,gt,transfer',kind,wl,wr⟩ := classifiedFirstJointCut f hf L L bs bs arch arch d
    (render k false) (render k true) (opt.getD t) (opt.getD t) (opt.getD t) el er
  have wins (b : Bool) : PairTurn f (atVertex G (pack d)) false
      ((inner b).bind (render k b)) rootChoice last := by cases b <;> assumption
  refine ⟨k,inner,last,more.trans gt,hk,?_,plain,transfer',wins⟩
  intro b
  rcases kind b with p|m
  · exact (noPlainHandoff G free f hf floor base _ _ (bindPlain _ _ p (plain b)) _ (wins b)).elim
  · exact m

end
end W19MixedUnaryInside
