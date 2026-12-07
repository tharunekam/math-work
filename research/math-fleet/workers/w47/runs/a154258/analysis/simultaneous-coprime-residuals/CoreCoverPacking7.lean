module

prelude
public import CoreDivisorAvoidance
public import CoreExact7
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem avoids_6_iff (n : Nat) : Avoids 6 n ↔ Sharp7.Shape n := by
  constructor
  · intro avoids
    rcases Classical.em (Sharp7.Shape n) with yes|no
    · exact yes
    · have small : n < 69 := by unfold Sharp7.Shape at no; omega
      have cert := Sharp7.v0_69 n (Nat.zero_le _) small
      have cover : CoversAt n 6 (Sharp7.colors n) :=
        of_decide_eq_true (by simpa only [Sharp7.valid, if_neg no] using cert)
      exact False.elim (not_avoids_of_finite_cover (by omega) _ cover avoids)
  · intro yes
    obtain ⟨B,rows⟩ := (seven_coprime_iff n).mpr yes
    exact avoids_of_coprime (by decide : 6<7) rows

theorem cover_packing_7 (n : Nat) :
    Avoids 6 n ↔ ∃ B, CandidateConclusion 7 B n :=
  (avoids_6_iff n).trans (seven_coprime_iff n).symm

#print axioms avoids_6_iff
#print axioms cover_packing_7
end A154258.ResidueCertificate.Core
