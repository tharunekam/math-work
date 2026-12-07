module

prelude
public import CoreDivisorAvoidance
public import CoreExact8
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem avoids_7_iff (n : Nat) : Avoids 7 n ↔ Sharp8.Shape n := by
  constructor
  · intro avoids
    rcases Classical.em (Sharp8.Shape n) with yes|no
    · exact yes
    · have small : n < 92 := by unfold Sharp8.Shape at no; omega
      have cert := Sharp8.v0_92 n (Nat.zero_le _) small
      have cover : CoversAt n 7 (Sharp8.colors n) :=
        of_decide_eq_true (by simpa only [Sharp8.valid, if_neg no] using cert)
      exact False.elim (not_avoids_of_finite_cover (by omega) _ cover avoids)
  · intro yes
    obtain ⟨B,rows⟩ := (eight_coprime_iff n).mpr yes
    exact avoids_of_coprime (by decide : 7<8) rows

theorem cover_packing_8 (n : Nat) :
    Avoids 7 n ↔ ∃ B, CandidateConclusion 8 B n :=
  (avoids_7_iff n).trans (eight_coprime_iff n).symm

#print axioms avoids_7_iff
#print axioms cover_packing_8
end A154258.ResidueCertificate.Core
