import SavagePrefix
import SavageConcrete

namespace OMA.S_mo_455291

open Cert SavageGoProof

theorem savageGoCycle : SourceTarget := by
  have hs : Relation.ReflTransGen step (start 41 12) seed :=
    reachBalancedLive seedBlack seedWhite seed_disjoint seed_equal_card seedBlackLive seedWhiteLive
  have hentry : step seed entry := ⟨openingMove, seed_plays, seed_after⟩
  have hphase : step entry phase1 := ⟨move0, entry_plays, entry_after⟩
  refine ⟨41, 12, by decide, by decide, phase1, (hs.tail hentry).tail hphase,
    move1, phase1_plays, ?_, ?_⟩
  · rw [phase1_captured]
    refine ⟨(⟨13, by decide⟩, ⟨0, by decide⟩), ?_⟩
    change _ ∈ boardSet gone1Bits
    rw [mem_boardSet]
    decide
  · rw [phase1_after]
    have s2 : step phase2 phase3 := ⟨move2, phase2_plays, phase2_after⟩
    have s3 : step phase3 phase4 := ⟨move3, phase3_plays, phase3_after⟩
    have s4 : step phase4 phase5 := ⟨move4, phase4_plays, phase4_after⟩
    have s5 : step phase5 phase0 := ⟨move5, phase5_plays, phase5_after⟩
    have s0 : step phase0 phase1 := ⟨move0, phase0_plays, phase0_after⟩
    exact ((((Relation.ReflTransGen.single s2).tail s3).tail s4).tail s5).tail s0

theorem main : SourceTarget := savageGoCycle

end OMA.S_mo_455291
