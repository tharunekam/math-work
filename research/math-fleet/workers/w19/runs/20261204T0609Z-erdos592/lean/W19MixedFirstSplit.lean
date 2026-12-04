/- SPDX-License-Identifier: Apache-2.0
At a unary root, descend through actual unary positive children until an
Architect quota creates two or more occupied immediate children. At that
first branching depth, separate the two projections' exclusive marked
children and give them a common final marked child. This is the local
geometry of Schipperus's inside construction, not its later global replay.
-/
import W19MixedUnaryInside
import W19StackSeam
namespace W19MixedFirstSplit
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19ControlShape
  W19MarkedCuts W19CausalCursor W19PredictedHeader W19NestedFirstCut W19LimitStagePairs W19OmegaRows
  W19MixedUnaryInside W19LateCursorStack W19StackSeam
noncomputable section

/-- Every added frame has already allocated its unique common marked
child. All indices and tuple constructors survive in its typed cursor. -/
inductive UnaryFrames {H : ℕ} : {d e : ℕ}→Stack H d→Stack H e→Prop where
  | here {d} (k : Stack H d) : UnaryFrames k k
  | step {d e} {k : Stack H (d+1)} {q : Stack H e}
      (c : NodeCursor (Value d) (Value d→Value (d+1)) []) :
      UnaryFrames (.frame c k) q → UnaryFrames k q

def bands (n : ℕ) : List HeaderReader :=
  List.replicate (n+1) .second ++ List.replicate (n+1) .first ++ [.both]

theorem bandCounts (b : Bool) (n : ℕ) : headerCount b (bands n)=n+2 := by
  cases b <;> simp [bands,headerCount,HeaderReader.reads]

abbrev live {H : ℕ} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (j : Value H→Carrier) :=
  fun p => PairTurn f (atVertex G j) true p rootChoice

def Found {H d : ℕ} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (j : Value H→Carrier)
    (k : Stack H d) (late : ℕ) : Prop :=
  ∃ (e n : ℕ) (u : Stack H (e+1)) (c : NodeCursor (Value e) (Value (e+1)) (bands n))
    (t : ℕ),e+1≤d ∧ UnaryFrames k u ∧ (∀ rs∈pending u, rs=[]) ∧ late<t ∧
    ∀ b,live G f j (c.run b (sub e) (render u b)) t

theorem descend {H} (G : SimpleGraph Carrier) (free : G.CliqueFree 3) (f : ℕ→ℕ)
    (hf : StrictMono f) (floor : ℕ) (base : PairTurn f (mixedPay G) true rootChoice rootChoice floor)
    (j : Value H→Carrier) (d : ℕ) (k : Stack H d) (empty : ∀ rs∈pending k,rs=[])
    (a late : ℕ) (w : live G f j ((sub d true).bind (render k false)) a) : Found G f j k late := by
  let L := live G f j
  have bl : BuilderStep f L := leftTurnBuilder f (atVertex G j) (fun h => h.1) rootChoice
  induction d generalizing a late with
  | zero =>
    have high : ∀ᶠ i in atTop,late<f i := (eventually_gt_atTop late).mono fun i hi => hi.trans_le (hf.id_le i)
    have builder : L (.builder fun v => .cut (render k false v)) a := w
    obtain ⟨i,_,wi⟩ := (high.and (bl _ a builder)).exists
    exact (noPlainHandoff G free f hf floor base j _ ((exhausted k empty _).2) _ wi).elim
  | succ d ih =>
    have same : render k false=render k true := funext fun v => (exhausted k empty v).1
    obtain ⟨n,hn⟩ := w
    have wl : L ((node (n+1) (sub d)).bind (render k false)) a := hn
    have wr : L ((node (n+1) (sub d)).bind (render k true)) a := same ▸ wl
    cases n with
    | succ n =>
      obtain ⟨c,t,lt,sl,sr⟩ := openHeader k (bands n) f hf L L bl bl a a (max a late)
        (by rw [bandCounts]; exact wl) (by rw [bandCounts]; exact wr)
      exact ⟨d,n,k,c,t,le_rfl,.here _,empty,(le_max_right a late).trans_lt lt,fun b => by cases b <;> assumption⟩
    | zero =>
      obtain ⟨c,t,lt,sl,sr⟩ := openHeader k [.both] f hf L L bl bl a a (max a late) wl wr
      obtain ⟨c',opt,high,left,_⟩ := c.split (sub d) (subFalsePlain d) f hf L L bl bl
        (render k false) (render k true) t t t sl sr
      let k' : Stack H d := .frame c' k
      have empty' : ∀ rs∈pending k',rs=[] := by simpa [k',pending] using empty
      have next : L ((sub d true).bind (render k' false)) (opt.getD t) := left
      have before : late<opt.getD t := by
        cases opt with
        | none => exact (le_max_right a late).trans_lt lt
        | some v => exact ((le_max_right a late).trans_lt lt).trans (high v rfl)
      obtain ⟨e,n,u,c1,t1,depth,path,emp,hi,wins⟩ := ih k' empty' (opt.getD t) (opt.getD t) next
      exact ⟨e,n,u,c1,t1,depth.trans (Nat.le_succ d),.step c' path,emp,before.trans hi,wins⟩

/-- Start from the literal unary root after its height has already been
selected. The first branching is strictly below that root. -/
theorem fromUnary {G : SimpleGraph Carrier} (free : G.CliqueFree 3) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (base : PairTurn f (mixedPay G) true rootChoice rootChoice floor) (d a late : ℕ)
    (w : PairTurn f (atVertex G (pack d)) true (node 1 (sub d)) rootChoice a) :
    ∃ (lower : NodeCursor (Value d) (Value d→Value (d+1)) []),
      Found G f (pack d) (.frame lower .root) late := by
  let L := live G f (pack d)
  let up : Stack (d+1) (d+1) := .root
  have bl : BuilderStep f L := leftTurnBuilder f (atVertex G (pack d)) (fun h => h.1) rootChoice
  have start (b : Bool) : L ((node (headerCount b [.both]) (sub d)).bind (render up b)) a := by
    have eq := congrArg (fun p : Script (Word (Value d)) => L p a) (W19OutsideRoot.bindDone (node 1 (sub d)))
    cases b <;> exact eq.mpr w
  obtain ⟨c,t,_,sl,sr⟩ := openHeader up [.both] f hf L L bl bl a a (max a late) (start false) (start true)
  obtain ⟨c',opt,_,left,_⟩ := c.split (sub d) (subFalsePlain d) f hf L L bl bl
    (render up false) (render up true) t t t sl sr
  exact ⟨c',descend G free f hf floor base (pack d) d (.frame c' .root)
    (by simp [pending]) (opt.getD t) late left⟩

/-- The actual mixed game supplies a separated first split at every
sufficiently late first height option, even before its quota is known. -/
theorem mixedRoot {G : SimpleGraph Carrier} (free : G.CliqueFree 3) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (w : PairTurn f (mixedPay G) true rootChoice rootChoice floor) :
    ∀ᶠ i in atTop,∀ late,Found G f (pack (f i)) .root late := by
  have child := leftTurnBuilder f (mixedPay G) (fun h => h.1) rootChoice _ floor w
  apply child.mono
  intro i wi late
  let d := f i
  have opened : live G f (pack d) (root d) d := (W19MixedRootOpening.mapLeft ..).mpr wi
  obtain ⟨q,qlive⟩ := opened
  cases q with
  | zero =>
    exact (noPlainOpening f (atVertex G (pack d)) (fun h => h.1) (fun _ _ _ h => h.2)
      _ (subFalsePlain (d+1)) d qlive).elim
  | succ q =>
    cases q with
    | zero =>
      obtain ⟨lower,e,n,u,c,t,dep,path,emp,hi,both⟩ := fromUnary free f hf floor w d d late qlive
      exact ⟨e,n,u,c,t,dep.trans (Nat.le_succ d),.step lower path,emp,hi,both⟩
    | succ n =>
      let up : Stack (d+1) (d+1) := .root
      let L := live G f (pack d)
      have bl : BuilderStep f L := leftTurnBuilder f (atVertex G (pack d)) (fun h => h.1) rootChoice
      have start (b : Bool) : L ((node (headerCount b (bands n)) (sub d)).bind (render up b)) d := by
        rw [bandCounts]
        have eq := congrArg (fun p : Script (Word (Value d)) => L p d) (W19OutsideRoot.bindDone (node (n+2) (sub d)))
        exact eq.mpr qlive
      obtain ⟨c,t,hi,sl,sr⟩ := openHeader up (bands n) f hf L L bl bl d d (max d late) (start false) (start true)
      exact ⟨d,n,up,c,t,le_rfl,.here _,by simp [up,pending],(le_max_right _ _).trans_lt hi,
        fun b => by cases b <;> assumption⟩

end
end W19MixedFirstSplit
