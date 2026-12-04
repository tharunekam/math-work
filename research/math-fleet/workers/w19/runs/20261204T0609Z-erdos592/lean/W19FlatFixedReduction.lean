/- SPDX-License-Identifier: Apache-2.0
Transfer arbitrary flat-right physical schedules to the original fixed-record obstruction.
-/
import W19FixedInsideObstruction
import W19SixGapTables
import W19PrefixGraft
namespace W19FlatFixedReduction
open W19GlobalTurns W19LateBranchRules W19FamilyReduction W19ActualTraceCover W19FixedOrEscaping
  W19AlignedPhysicalTrees W19GapSchedule W19PrefixGraft W19MarkedCuts W19PhysicalRecordTable
  W19ShapeCodec W19ExactWord

abbrev FlatSchedules := ∀ (u : Height) (xs : List Height),
  Certified ((u::xs).map val) (List.replicate xs.length 1)

theorem right_ne_flat (cert : FlatSchedules) (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (fixed k P) floor) (inside : ∀ t : Trace floor,P t.label → t.side=true) :
    k.2≠architectRecord (true,List.replicate (k.2.sum-1) 1) := by
  obtain ⟨low,bal,⟨t,ok,key⟩,reject⟩ := W19FixedInsideObstruction.obstruction P bad nt f hf floor k win inside
  have sorted : (0::t.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨a,_⟩ := t.woven.localNumbers
  obtain ⟨l,lp,hr,lc⟩ := W19PhysicalRecordTable.actual t.leftRead (sorted.sublist (a.cons_cons 0))
  have lk : k.1=t.leftEvents.filterMap countEvent := (congrArg Prod.fst key).symm
  have counts := (W19FixedInsideObstruction.fixed_counts t (show fixed k P t.label from ⟨ok,key⟩)).1
  have len := W19SixTableAnalysis.lengths l
  have long : 0<leafCount l := by omega
  have leftEq := (lk.trans hr).trans (W19SixTableAnalysis.record_of_positive_count l lp long)
  cases eq : W19SixTableAnalysis.heights l with
  | nil => rw [eq] at len; simp at len; omega
  | cons u xs =>
    rw [eq] at leftEq len
    simp only [List.length_cons] at len
    have n : xs.length=k.2.sum-1 := by omega
    obtain ⟨x,y,z,ks,aa,ab,ba,bb,ca,cb,o⟩ := cert u xs
    obtain ⟨es,_,accept⟩ := acceptsGaps x y z _ _ ks aa ab ba bb ca cb o
    intro rightEq
    rw [←n] at rightEq
    rw [←leftEq,←rightEq] at accept
    exact Bool.noConfusion ((reject es).symm.trans accept)

end W19FlatFixedReduction
