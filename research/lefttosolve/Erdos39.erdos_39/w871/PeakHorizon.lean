prelude
import PeakPrefix
import UnboundedPrimes
import FiniteHorizon123

namespace Erdos39.PeakHorizon
open PeakSequence PeakPrefix Arc123Arithmetic

private theorem many : ManyPrimes := by
  intro n
  obtain ⟨p,h,_,prime⟩ := UnboundedPrimes.exists_prime_above n
  exact ⟨p,h,prime⟩

/-- An arbitrary finite Sidon prefix persists in one infinite Sidon set
which reaches half the square root at arbitrarily large cutoffs. -/
theorem extend_any (S : List Nat) (hs : Sidon (·∈S)) :
    ∃ A : Nat → Prop, (∀ x∈S, A x) ∧ Sidon A ∧ Peaks A :=
  from_finite many S hs

/-- The same infinite set contains all 124 specified dyadic-band subsets
and has square-root-sized prefixes at unbounded cutoffs. -/
theorem peaks_with_all_bands :
    ∃ A : Nat → Prop, Sidon A ∧ Peaks A ∧
      ∃ S : List Nat, S.Nodup ∧ S.length=742200785480940 ∧ (∀ x∈S, A x) ∧
        (∀ x<491*2^124, A x ↔ x∈S) ∧
        ∀ j<124, ∃ B : List Nat, B.Nodup ∧ B.length=quota j ∧
          ∀ x∈B, x∈S ∧ 491*2^j≤x ∧ x<491*2^(j+1) := by
  obtain ⟨S,nd,len,bands,rule⟩ := FiniteHorizon123.exists_sidon_in_all_bands
  obtain ⟨A,contains,preserved,sidon,peaks⟩ := preserve_cutoff many (491*2^124) S rule
  exact ⟨A,sidon,peaks,S,nd,len,contains,preserved,bands⟩

end Erdos39.PeakHorizon
