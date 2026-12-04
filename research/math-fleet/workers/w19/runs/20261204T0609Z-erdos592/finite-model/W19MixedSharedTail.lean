/- SPDX-License-Identifier: Apache-2.0 -/
import W19SharedHeightGraft
import W19SharedSeed
import W19FixedTraceDichotomy

namespace W19MixedSharedTail
open W19AlignedPhysicalTrees W19GapSchedule W19PredictedHeader W19MaskedOwnerTree
  W19ExactChoices W19ExactWord W19FamilyReduction W19GlobalTurns W19ActualTraceCover
  W19FixedOrEscaping W19LateBranchRules W19ShapeCodec W19SixTableAnalysis
open private nearA nearB nearC nearKeys nearOrder nearProfiles from W19SharedSeed

abbrev leftTail : List Height := [.one,.two,.three,.two,.one]
abbrev rightTail : List Height := [.three,.one,.one,.one]

theorem certificate (P : List Height) :
    W19PrefixGraft.Certified ((P++leftTail).map val) ((P++rightTail).map val) := by
  obtain ⟨a,b,c,d,e,f⟩ := nearProfiles
  have lx : leftTail.map val=W19SharedSeed.X := rfl
  have ry : rightTail.map val=W19SharedSeed.nearY := rfl
  rw [List.map_append,List.map_append,lx,ry]
  exact W19SharedHeightGraft.certificate P nearA nearB nearC
    rfl rfl rfl a b c d e f nearOrder

theorem triangle (P : List Height) (g : Family)
    (hl : g.leftRecord=architectRecord (true,(P++leftTail).map val))
    (hr : g.rightRecord=architectRecord (true,(P++rightTail).map val))
    (floor : ℕ) (win : RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,ks,a,b,c,d,e,f,o⟩ := certificate P
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr a b c d e f o floor win

/-- No pair of physical height tables on an actual accepted trace of this
triangle-free fixed-record win can share an arbitrary prefix followed by
these two tails. Both records refer to the same trace and winning sequence. -/
theorem excludes (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (fixed k P) floor) (t : Trace floor) (ok : fixed k P t.label)
    (l r : W19PhysicalRecordTable.Table) (phy : W19FixedTraceDichotomy.Physical t l r)
    (Q : List Height) : ¬(heights l=Q++leftTail ∧ heights r=Q++rightTail) := by
  rintro ⟨hl,hr⟩
  obtain ⟨lp,rp,ld,rd,lc,rc,ml,mr,_⟩ := phy
  have leq := (congrArg Prod.fst ok.2).symm.trans (ld.trans (record_of_positive_count l lp (by omega)))
  have req := (congrArg Prod.snd ok.2).symm.trans (rd.trans (record_of_positive_count r rp (by omega)))
  let g : Family := ⟨f,hf,k.1,k.2,fixed k P,fun e => bad e.1,
    fun _ _ _ _ _ e => ⟨congrArg Prod.fst e.2,congrArg Prod.snd e.2⟩⟩
  obtain ⟨a,b,c,s,ab,ac,bc⟩ := triangle Q g (by simpa only [hl] using leq)
    (by simpa only [hr] using req) floor win
  exact nt ⟨a,b,c,_,_,_,_,_,_,s,ab.1,ac.1,bc.1⟩
end W19MixedSharedTail
