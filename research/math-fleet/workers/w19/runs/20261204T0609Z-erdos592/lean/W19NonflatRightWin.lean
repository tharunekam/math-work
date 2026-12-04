/- SPDX-License-Identifier: Apache-2.0
An original winning fixed inside countergraph record always has a non-flat right profile.
-/
import W19FixedRightGapWitness
import W19AllFlatOne
namespace W19NonflatRightWin
open W19GlobalTurns W19LateBranchRules W19FamilyReduction W19ActualTraceCover W19FixedOrEscaping
  W19AlignedPhysicalTrees W19GapSchedule W19MarkedCuts W19PhysicalRecordTable W19ShapeCodec

theorem fixed (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (W19FixedOrEscaping.fixed k P) floor) (inside : ∀ t : Trace floor,P t.label → t.side=true) :
    k.2≠architectRecord (true,List.replicate (k.2.sum-1) 1) ∧
    ∀ t : Trace floor,W19FixedOrEscaping.fixed k P t.label →
      7≤t.leftEvents.count .cut ∧ 6≤t.rightEvents.count .cut ∧
      ∃ r : Table,Positive r ∧ t.rightEvents.filterMap countEvent=digits r ∧
        (Height.two∈W19SixTableAnalysis.heights r ∨ Height.three∈W19SixTableAnalysis.heights r) :=
  ⟨W19FlatFixedReduction.right_ne_flat W19AllFlatOne.certificate P bad nt f hf floor k win inside,
    W19FixedRightGapWitness.trace W19AllFlatOne.certificate P bad nt f hf floor k win inside⟩

theorem witness (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (W19FixedOrEscaping.fixed k P) floor) (inside : ∀ t : Trace floor,P t.label → t.side=true) :
    ∃ t : Trace floor,P t.label ∧ record t.label=k ∧ t.side=true ∧
      (∀ v∈t.allEvents.filterMap Event.number,v∈Set.range f) ∧
      7≤t.leftEvents.count .cut ∧ 6≤t.rightEvents.count .cut ∧
      ∃ r : Table,Positive r ∧ t.rightEvents.filterMap countEvent=digits r ∧
        (Height.two∈W19SixTableAnalysis.heights r ∨ Height.three∈W19SixTableAnalysis.heights r) := by
  obtain ⟨t,ok,seq⟩ := W19SixCutReservoir.witness (W19FixedOrEscaping.fixed k P) (fun h => bad h.1) f floor win
  exact ⟨t,ok.1,ok.2,inside t ok.1,seq,(fixed P bad nt f hf floor k win inside).2 t ok⟩

end W19NonflatRightWin
