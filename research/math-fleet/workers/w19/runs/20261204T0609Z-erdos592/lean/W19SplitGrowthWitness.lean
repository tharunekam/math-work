/- SPDX-License-Identifier: Apache-2.0
A prescribed child of a genuine splitting address has a complete physical
witness with quantitative cut growth. All continuations can be restricted
to any later common strictly increasing subsequence.
-/
import W19SplitTracePrefix
import W19UnmarkedInsideObstruction
namespace W19SplitGrowthWitness
open W19PlainFinish W19ControlShape W19CursorTransfer W19RecordedChoice W19GamePrediction
  W19GlobalTurns W19LateBranchRules W19FamilyReduction W19FixedOrEscaping W19DivergingBuilder
  W19SingleClockBarrier W19HigmanClock W19IncreasingRecordBarrier W19ActualTraceCover
  W19SplitTracePrefix W19StrictRecordGrowth W19MarkedCuts W19UnmarkedInsideObstruction

structure Certificate (floor : ℕ) (P : Pay V V) (pre : List Event) (move : ℕ)
    (tailClock : ℕ→ℕ) (k : Key) (bound : ℕ) where
  trace : Trace floor
  suffix : List Event
  payoff : P trace.label
  exactRecord : record trace.label=k
  events : trace.allEvents=pre ++ .builder move::suffix
  late : ∀ v∈suffix.filterMap Event.number,v∈Set.range tailClock
  grows : bound≤6*trace.leftEvents.count .cut+2

def Active (P : Pay V V) (g : ℕ→ℕ) (floor : ℕ) (p : List ℕ)
    (kids : ℕ→LabelledGame Result) : Prop :=
  original g (rootGame floor) p=.builder kids ∧
    Nonempty (Split P record (fun m => (kids (g m)).reindex g))

def Supported (P : Pay V V) (g h : ℕ→ℕ) (floor : ℕ) (p : List ℕ)
    (kids : ℕ→LabelledGame Result) (c : ℕ→Key) : Prop :=
  ∀ n≥Encodable.encode p,
    ((kids ((g∘h) n)).score (fixed (c n) P)).outcome (g∘h) true ∧
    (∀ i<n,c n≠c i) ∧ (∀ j≥n,keyLE (c n) (c j)) ∧
    ∀ (s : ℕ→ℕ),StrictMono s → Nonempty
      (Certificate floor P (addressEvents g (rootGame floor) p) ((g∘h) n)
        ((g∘h)∘s) (c n) (weight (c (Encodable.encode p))+(n-Encodable.encode p)))

theorem joint (P : Pay V V) (bad : ¬P none) (f : ℕ→ℕ) (floor : ℕ)
    (win : RootWin f P floor) (miss : ¬FixedWin P f floor) :
    ∃ (a b : ℕ→ℕ), StrictMono a ∧ StrictMono b ∧
      (∀ n, RootWin (f∘a∘b) (avoiding (smallKeys n) P) floor ∧
        ∀ t : Trace floor,avoiding (smallKeys n) P t.label → n<t.leftEvents.count .cut) ∧
      (W19SplittingBarrier.stop P record ((rootGame floor).reindex (f∘a))).outcome b true ∧
      ∀ p kids,Active P (f∘a) floor p kids → ∃ c,Supported P (f∘a) b floor p kids c := by
  obtain ⟨a,b,ha,hb,avoid,stop,sites⟩ := W19UnifiedInsideBranch.joint P f floor win miss
  refine ⟨a,b,ha,hb,avoid,stop,?_⟩
  intro p kids here
  obtain ⟨c,hc⟩ := sites p kids here.1 here.2
  refine ⟨c,?_⟩
  intro n hn
  obtain ⟨w,hd,hm⟩ := hc n hn
  refine ⟨w,hd,hm,?_⟩
  intro s hs
  have w' := PairGame.outcomeSubsequence _ _ s hs true w
  obtain ⟨t,u,ok,eq,late⟩ := through (P:=fixed (c n) P) (fun h => bad h.1) here.1 w'
  have en : Encodable.encode p+(n-Encodable.encode p)=n := by omega
  have growth := W19PhysicalRecordGrowth.cuts_grow c (Encodable.encode p)
    (fun j hj => (hc j hj).2.1) (fun j hj => (hc j hj).2.2) (n-Encodable.encode p)
    t (by rw [en]; exact ok.2)
  exact ⟨⟨t,u,ok.1,ok.2,eq,late,growth⟩⟩

theorem graph_facts {floor : ℕ} {G : SimpleGraph V} {pre move tail k bound}
    (w : Certificate floor (markedInside G) pre move tail k bound) :
    G.Adj w.trace.x w.trace.y ∧ w.trace.side=true ∧
      w.trace.leftEvents.count .cut=w.trace.rightEvents.count .cut+1 ∧
      bound≤6*w.trace.rightEvents.count .cut+8 := by
  obtain ⟨edge,side⟩ := w.payoff
  have dir : w.trace.side=true := side
  have eq := W19ActualCutBalance.inside w.trace dir
  have le := w.grows
  exact ⟨edge,dir,eq,by omega⟩

/-- For finitely many previously identified sites one physical Builder choice
works at all of them after their largest threshold. Future choices can be
restricted to the same later subsequence chosen after that shared move. -/
theorem together {m floor : ℕ} {P : Pay V V} {g h : ℕ→ℕ}
    {p : Fin m → List ℕ} {kids : Fin m → ℕ→LabelledGame Result} {c : Fin m → ℕ→Key}
    (live : ∀ i, Supported P g h floor (p i) (kids i) (c i))
    (n : ℕ) (large : ∀ i,Encodable.encode (p i)≤n)
    (s : ℕ→ℕ) (hs : StrictMono s) :
    Nonempty ((i : Fin m) →
      Certificate floor P (addressEvents g (rootGame floor) (p i)) ((g∘h) n)
        ((g∘h)∘s) (c i n) (weight (c i (Encodable.encode (p i)))+(n-Encodable.encode (p i)))) := by
  exact ⟨fun i => Classical.choice ((live i n (large i)).2.2.2 s hs)⟩

end W19SplitGrowthWitness
