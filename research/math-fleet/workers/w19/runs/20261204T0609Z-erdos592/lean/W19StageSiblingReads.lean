/- SPDX-License-Identifier: Apache-2.0
At a genuine head-zero slot, the next stage contains no Architect signal.
Its first event is a physical Builder event: two successive cuts contradict
the exact tokenization of a completed read. Distinct stage intervals order
the resulting values. stageInterval and stageBoundMono are from @aliuyar1234
in the accepted Erdos 591 proof, OMA 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19StagedConeBudget
import W19PhysicalTrace
import W19TwoPart7
namespace W19StageSiblingReads
open Erdos591Proof W19FrontierWeight W19RootFrontierWeight W19PhysicalStages W19FrontierCursor
  W19StageFrontierTrace W19StageFrontierUpdate W19MarkedCuts W19ControlShape W19CursorTransfer
  W19StagedConeBudget W19OutsideOrdinal W19PhysicalTrace
noncomputable section

def Clean (afterCut : Bool) : List Event → Prop
  | [] => True
  | .cut::s => afterCut=false ∧ Clean true s
  | _::s => Clean false s

theorem tokens_clean (ts : List Token) (b : Bool) : Clean b (ts.flatMap Token.trace) := by
  induction ts generalizing b with
  | nil => trivial
  | cons z zs ih =>
    cases z with
    | arch | index | cell => exact ih false
    | marked => exact ⟨rfl,ih true⟩

theorem collision (b : Bool) (u v : List Event) : ¬Clean b (u++ .cut :: .cut :: v) := by
  induction u generalizing b with
  | nil => exact fun h => Bool.noConfusion h.2.1
  | cons a as ih =>
    cases a with
    | cut => exact fun h => ih true h.2
    | architect | builder => exact ih false

theorem sorted_read {g : ℕ → ℕ} (hg : StrictMono g) (d j : ℕ) {x}
    (hx : (table g d j).slot j=.inl x) :
    Reads (root d) ((trace g d j).map event) x ∧ Clean false ((trace g d j).map event) := by
  have r := reads _ (HeightTwoGame.finalStageReads g (raw d) j x hx).1
  have all := HeightTwoGame.stageTraceIncreasing g hg (raw d) j [] (by simp)
  rw [List.append_nil] at all
  have sub := (HeightTwoGame.branchTraceSublist g (raw d) j).filterMap HeightTwoGame.Event.number
  have sorted : (0::((trace g d j).map event).filterMap Event.number).Pairwise (·<·) := by
    rw [numbers]
    exact all.sublist (sub.cons_cons 0)
  obtain ⟨ts,tsEq,_,_⟩ := rootPhysical d r sorted
  exact ⟨r,tsEq ▸ tokens_clean ts false⟩

theorem trace_prefix (g : ℕ → ℕ) (d : ℕ) {i j : ℕ}
    (desc : Relation.ReflTransGen HeightTwoGame.SlotChild i j) :
    ∃ tail,trace g d j=trace g d i++tail := by
  rcases desc.cases_tail with rfl|⟨k,ik,kj⟩
  · exact ⟨[],(List.append_nil _).symm⟩
  · exact HeightTwoGame.branchExtends _ _ (Relation.TransGen.tail' ik kj)

/-- A common pre-cut prefix at the parent gives an actual full endpoint
read from every completed descendant, with its first Builder value in the
chosen child stage's own numeric interval. -/
theorem first_builder {g : ℕ → ℕ} (hg : StrictMono g) {i : ℕ} {F : Frontier}
    (live : parsed g 2 i=some (0::F)) {u : List OEvent} (pref : trace g 2 i=u++[.cut])
    (k : ℕ) {x : N} (hx : x∈cone g (childIndex i k)) :
    ∃ v : Value 3,valueEquiv 3 v=x ∧ ∃ a∈(cell g 2 (Nat.pair i k)).events.filterMap HeightTwoGame.Event.number,
      ∃ tail, Reads (root 2) (u.map event ++ .cut :: .builder a :: tail) v := by
  let t := Nat.pair i k
  obtain ⟨j,v,desc,done,rfl⟩ := hx
  obtain ⟨rest,extended⟩ := trace_prefix g 2 desc
  have childEq : trace g 2 (childIndex i k)=trace g 2 i++(cell g 2 t).events := by
    simp only [childIndex,trace,HeightTwoGame.branchTrace,Nat.unpair_pair,t]
  rw [childEq,pref] at extended
  obtain ⟨rd,clean⟩ := sorted_read hg 2 j done
  rw [extended,List.map_append,List.map_append,List.map_append] at rd clean
  have con : control (cell g 2 t).events=[.cut] := (child_at_pair hg live k).2.2.1
  cases e : (cell g 2 t).events with
  | nil => rw [e] at con; contradiction
  | cons act vs =>
    cases act with
    | architect a =>
      rw [e] at con
      change W19MarkedCuts.Event.architect a :: _=[.cut] at con
      cases (List.cons.inj con).1
    | cut =>
      rw [e] at clean
      exact (collision false (u.map event) (vs.map event++rest.map event)
        (by simpa only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
          List.nil_append,event] using clean)).elim
    | builder a =>
      refine ⟨v,rfl,a,?_,vs.map event++rest.map event,?_⟩
      · exact List.mem_cons_self
      · rw [e] at rd
        simpa only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,event] using rd

theorem paired {g : ℕ → ℕ} (hg : StrictMono g) {i : ℕ} {F : Frontier}
    (live : parsed g 2 i=some (0::F)) (end' : ended g i) {j k : ℕ} (lt : j<k)
    {x y : N} (hx : x∈cone g (childIndex i j)) (hy : y∈cone g (childIndex i k)) :
    ∃ v w : Value 3,valueEquiv 3 v=x ∧ valueEquiv 3 w=y ∧
      ∃ pre a b l r, a<b ∧ Reads (root 2) (pre++ .cut :: .builder a :: l) v ∧
        Reads (root 2) (pre++ .cut :: .builder b :: r) w := by
  obtain ⟨pre,pref⟩ := end'
  obtain ⟨v,rfl,a,ha,l,rd⟩ := first_builder hg live pref j hx
  obtain ⟨w,rfl,b,hb,r,rd'⟩ := first_builder hg live pref k hy
  have h1 := (HeightTwoGame.stageInterval g hg (raw 2) ha).2
  have h2 := (HeightTwoGame.stageInterval g hg (raw 2) hb).1
  have ord := Nat.pair_lt_pair_right i lt
  exact ⟨v,w,rfl,rfl,pre.map event,a,b,l,r,(h1.trans ((HeightTwoGame.stageBoundMono g (raw 2)).monotone ord)).trans_lt h2,rd,rd'⟩

end
end W19StageSiblingReads
