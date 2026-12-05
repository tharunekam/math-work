import Final24To84
import CanonicalInterval86
import RankThreeJoined

/-! Combine the earlier signed 24–84 interval and the two independent reflection restrictions of the original branch. -/
namespace Green17Residual
open Green17Dyadic Green17Mirror280.Central Green17Mirror280.Groups

theorem canonical_iff_remaining :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔
    ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
      24≤(redPoints r).card → (redPoints r).card≤84 →
      r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
      (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) →
      redGap96 r → distinctClasses r → Conclusion r := by
  rw [h4_iff_range_24_to_84]
  constructor
  · intro core r red blue low high last penult tail _ _
    exact core r red blue low high last penult tail
  · intro core r red blue low high last penult tail
    by_contra bad
    exact bad (core r red blue low high last penult tail
      (original_red_gap_96 r red blue bad) (original_classes seven r red blue bad))

#print axioms canonical_iff_remaining
end Green17Residual
