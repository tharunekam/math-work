/- SPDX-License-Identifier: Apache-2.0
From the no-fixed-record marked graph win, derive a single actual reachable
splitting address. Every sufficiently large child carries a full countable
matching with its own prescribed pair of exact records.
-/
import W19SplitMatching
namespace W19SplitAddressMatching
open W19GamePrediction W19DivergingBuilder W19SplittingBarrier W19SingleClockBarrier
  W19SplitTracePrefix W19MarkedCuts W19GlobalTurns W19ActualTraceCover W19SplitGrowthWitness
  W19FamilyReduction W19IncreasingRecordBarrier W19FixedOrEscaping W19StrictRecordGrowth
  W19UnmarkedInsideObstruction W19SplitMatching Filter
noncomputable section

theorem address {A C : Type} (u : LabelledGame A) (P : A→Prop) (color : A→C)
    (f b : ℕ→ℕ) (w : (stop P color (u.reindex f)).outcome b true) :
    ∃ (p : List ℕ) (kids : ℕ→LabelledGame A),original f u p=.builder kids ∧
      Nonempty (Split P color (fun m => (kids (f m)).reindex f)) ∧
      ∀ v∈(addressEvents f u p).filterMap Event.number,v∈Set.range (f∘b) := by
  classical
  induction u with
  | terminal x => exact False.elim w
  | architect q ih =>
    obtain ⟨i,wi⟩ := w
    obtain ⟨p,kids,at',h,clock⟩ := ih i wi
    exact ⟨i::p,kids,at',h,clock⟩
  | builder q ih =>
    let t (m) := (q (f m)).reindex f
    by_cases here : Nonempty (Split P color t)
    · exact ⟨[],q,rfl,here,by simp [addressEvents]⟩
    change (stop P color (.builder t)).outcome b true at w
    rw [stop,if_neg here] at w
    obtain ⟨i,wi⟩ := w.exists
    obtain ⟨p,kids,at',h,clock⟩ := ih (f (b i)) wi
    refine ⟨b i::p,kids,at',h,?_⟩
    intro v hv
    change v∈f (b i)::(addressEvents f (q (f (b i))) p).filterMap Event.number at hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨i,rfl⟩
    · exact clock _ hv

def MatchingAt (G : SimpleGraph V) (floor : ℕ) (pre : List Event) (move : ℕ) (k : Key) : Prop :=
  ∃ t : ℕ→Trace floor,
    (∀ i,G.Adj (t i).x (t i).y ∧ (t i).side=true ∧ record (t i).label=k ∧
      ∃ suffix,(t i).allEvents=pre ++ .builder move::suffix) ∧
    ∀ i j,i<j → (t i).x≠(t j).x ∧ (t i).x≠(t j).y ∧ (t i).y≠(t j).x ∧ (t i).y≠(t j).y

theorem no_fixed (G : SimpleGraph V) (f : ℕ→ℕ) (strict : StrictMono f) (floor : ℕ)
    (win : RootWin f (markedInside G) floor) (miss : ¬FixedWin (markedInside G) f floor) :
    ∃ (a b : ℕ→ℕ) (p : List ℕ) (kids : ℕ→LabelledGame Result) (c : ℕ→Key),StrictMono a ∧ StrictMono b ∧
      Active (markedInside G) (f∘a) floor p kids ∧ Supported (markedInside G) (f∘a) b floor p kids c ∧
      (∀ v∈(addressEvents (f∘a) (rootGame floor) p).filterMap Event.number,v∈Set.range (f∘a∘b)) ∧
      ∀ᶠ n in atTop,MatchingAt G floor (addressEvents (f∘a) (rootGame floor) p) ((f∘a∘b) n) (c n) := by
  obtain ⟨a,b,ha,hb,_,stop',all⟩ := W19SplitGrowthWitness.joint (markedInside G)
    (fun h => h.1) f floor win miss
  obtain ⟨p,kids,at',split,clock⟩ := address (rootGame floor) _ _ (f∘a) b stop'
  have active : Active (markedInside G) (f∘a) floor p kids := ⟨at',split⟩
  obtain ⟨c,hc⟩ := all p kids active
  refine ⟨a,b,p,kids,c,ha,hb,active,hc,clock,?_⟩
  let L := ((addressEvents (f∘a) (rootGame floor) p).filterMap Event.number).length
  apply Filter.eventually_atTop.mpr
  refine ⟨Encodable.encode p+6*L+15,?_⟩
  intro n hn
  apply matching hc ((strict.comp ha).comp hb) n (by omega)
  dsimp [L] at hn
  omega

end
end W19SplitAddressMatching
