/- SPDX-License-Identifier: Apache-2.0
A winning root payoff either has a winning exact pair of full records on a
subsequence, or a single subsequence supports winning avoidance of every
prescribed finite bound on the actual number of cuts.
-/
import W19ActualCutBalance
import W19OutcomeFusion
import W19ExactWord
namespace W19FixedOrEscaping
open W19PlainFinish W19ControlShape W19CursorTransfer W19RecordedChoice W19GamePrediction
  W19GlobalTurns W19LateBranchRules W19FamilyReduction W19OutcomeFusion W19ExactChoices
  W19ExactWord W19ActualTraceCover W19PhysicalRecordTable W19ShapeCodec

abbrev Key := List ℕ × List ℕ
def record : Result → Key
  | none => ([],[])
  | some ((l,_),(r,_),_) => (l,r)

def fixed (k : Key) (P : Pay V V) (z : Result) := P z ∧ record z=k
def avoiding (ks : Finset Key) (P : Pay V V) (z : Result) := P z ∧ record z∉ks

def FixedWin (P : Pay V V) (f : ℕ→ℕ) (floor : ℕ) := ∃ (s : ℕ→ℕ) (k : Key),
  StrictMono s ∧ RootWin (f∘s) (fixed k P) floor

theorem dichotomy (P : Pay V V) (f : ℕ→ℕ) (floor : ℕ) (win : RootWin f P floor)
    (sets : ℕ→Finset Key) :
    FixedWin P f floor ∨ ∃ s : ℕ→ℕ, StrictMono s ∧
      ∀ n, RootWin (f∘s) (avoiding (sets n) P) floor := by
  classical
  by_cases someFixed : FixedWin P f floor
  · exact Or.inl someFixed
  right
  let p := markCounts (root 2) []
  let t := increasing (p.interleave p) floor
  apply fuse f (fun n => t.score (avoiding (sets n) P))
  intro n s hs
  let S := sets n
  let color (z : Result) : Option S := if h : record z∈S then some ⟨record z,h⟩ else none
  have subwin := PairGame.outcomeSubsequence (t.score P) f s hs true win
  obtain ⟨q,hq,tag,w⟩ := chooseLabel t P color (f∘s) subwin
  cases tag with
  | none =>
    refine ⟨q,hq,LabelledGame.outcomeTrue_mono t ?_ ((f∘s)∘q) w⟩
    intro z hz
    obtain ⟨hp,he⟩ := hz
    refine ⟨hp,?_⟩
    intro h
    simp [color] at he
    exact he h
  | some k =>
    apply someFixed.elim
    refine ⟨s∘q,k.val,hs.comp hq,LabelledGame.outcomeTrue_mono t ?_ ((f∘s)∘q) w⟩
    intro z hz
    obtain ⟨hp,he⟩ := hz
    refine ⟨hp,?_⟩
    simp only [color] at he
    split at he
    · exact congrArg Subtype.val (Option.some.inj he)
    · contradiction

def smallRecords (n : ℕ) : Finset (List ℕ) :=
  ((List.range (n+1)).flatMap (fun j => (W19TableEnumeration.tables j).map digits)).toFinset

def smallKeys (n : ℕ) : Finset Key := (smallRecords n) ×ˢ (smallRecords n)

theorem finite_at_cut_bound {floor : ℕ} (t : Trace floor) (n : ℕ)
    (bound : t.leftEvents.count .cut≤n) : record t.label ∈ smallKeys n := by
  obtain ⟨l,hl,r,hr,dl,dr⟩ := W19ActualCutBalance.recordedTables t
  have br : t.rightEvents.count .cut≤n := by
    cases s : t.side with
    | true => have := W19ActualCutBalance.inside t s; omega
    | false => have := W19ActualCutBalance.outside t s; omega
  have inc {j : ℕ} (k : Table) (hk : k∈W19TableEnumeration.tables j) (le : j≤n) :
      digits k∈smallRecords n := by
    apply List.mem_toFinset.mpr
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le le),List.mem_map.mpr ⟨k,hk,rfl⟩⟩
  apply Finset.mem_product.mpr
  change t.leftEvents.filterMap countEvent ∈ smallRecords n ∧ t.rightEvents.filterMap countEvent ∈ smallRecords n
  rw [dl,dr]
  exact ⟨inc l hl bound,inc r hr br⟩

theorem wins_with_large_cuts (P : Pay V V) (f : ℕ→ℕ) (floor : ℕ)
    (win : RootWin f P floor) (noFixed : ¬FixedWin P f floor) :
    ∃ s : ℕ→ℕ, StrictMono s ∧ ∀ n,
      RootWin (f∘s) (avoiding (smallKeys n) P) floor ∧
      ∀ t : Trace floor,avoiding (smallKeys n) P t.label → n<t.leftEvents.count .cut := by
  obtain ⟨s,hs,w⟩ := (dichotomy P f floor win smallKeys).resolve_left noFixed
  exact ⟨s,hs,fun n => ⟨w n,fun t ht => lt_of_not_ge (fun low => ht.2 (finite_at_cut_bound t n low))⟩⟩

theorem fixed_has_no_word (P : Pay V V) (bad : ¬P none) (noTriangle : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : Key) (win : RootWin f (fixed k P) floor)
    (word : List W19ExactBoard.Event) : accepts k.1 k.2 word=false := by
  by_contra! ok
  let g : Family := ⟨f,hf,k.1,k.2,fixed k P,fun h => bad h.1,
    fun _ _ _ _ _ h => ⟨congrArg Prod.fst h.2,congrArg Prod.snd h.2⟩⟩
  obtain ⟨a,b,c,s,hab,hac,hbc⟩ := certificate g word (Bool.eq_true_of_not_eq_false ok) floor win
  exact noTriangle ⟨a,b,c,_,_,_,_,_,_,s,hab.1,hac.1,hbc.1⟩
end W19FixedOrEscaping
