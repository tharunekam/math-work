module

prelude
public import CoreBeforeGap
public import CoreFirstGap
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

def StrictGap (n : Nat) : Prop :=
  ∃ k, Avoids k n ∧ ∀ B, ¬CandidateConclusion (k+1) B n

theorem avoidance_down {a b n : Nat} (le : a≤b) (ab : Avoids b n) : Avoids a n := by
  intro p big
  let q (i : Fin b) := if h : i.val<a then p ⟨i,h⟩ else 2
  have qb (i : Fin b) : 1<q i := by
    dsimp [q]
    split
    · exact big _
    · decide
  obtain ⟨h,e,sz,odd,free⟩:=ab q qb
  refine ⟨h,e,sz,odd,?_⟩
  intro i
  have y:=free (⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩ : Fin b)
  simpa only [q,dif_pos i.isLt] using y

theorem packing_down {a b B n : Nat} (le : a≤b) (cert : CandidateConclusion b B n) :
    CandidateConclusion a B n := by
  obtain ⟨w,entry,pairs⟩:=cert
  let lift (i : Fin a) : Fin b := ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩
  exact ⟨fun i=>w (lift i),fun i=>entry _,fun i j ij=>pairs (lift i) (lift j) ij⟩

/-- 443 is the first integer for which the divisor hitting number strictly
exceeds the pairwise coprime packing number among all eligible odd residuals ≥3. -/
theorem first_strict_gap_443 : StrictGap 443 ∧ ∀ n, StrictGap n → 443≤n := by
  refine ⟨⟨14,Gap443.avoids_fourteen,fun B pack=>?_⟩,?_⟩
  · have bound:=Gap443.packing_bound pack
    omega
  · intro n gap
    rcases Nat.lt_or_ge n 443 with small|large
    · obtain ⟨r,B,packed,hit⟩:=BeforeGap.agreement_before_443 n small
      obtain ⟨k,avoid,nopack⟩:=gap
      rcases Nat.lt_or_ge k r with lt|ge
      · exact False.elim (nopack B (packing_down (by omega) packed))
      · exact False.elim (hit (avoidance_down ge avoid))
    · exact large

#print axioms first_strict_gap_443
end A154258.ResidueCertificate.Core
