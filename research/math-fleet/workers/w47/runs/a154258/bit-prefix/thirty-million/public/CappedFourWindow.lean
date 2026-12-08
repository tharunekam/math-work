module
prelude
public import CroppedBitBasis
public import CappedFourRows
import FourMFactorCheck

@[expose] public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def CappedFourRange (a b : Nat) : Prop :=
  ∀ n, a ≤ n → n ≤ b → CoreBounded 121397 n

theorem join_capped_four {a b c : Nat} (l : CappedFourRange a b)
    (r : CappedFourRange (b+1) c) : CappedFourRange a c := by
  intro n h₁ h₂
  by_cases inside : n ≤ b
  · exact l n h₁ inside
  · exact r n (by omega) h₂

theorem from_four_window {o lo hi flags n : Nat}
    (crop : flags = (P >>> o) &&& (2^(hi+1)-1))
    (cover : coverTest flags lo hi cappedRows = true)
    (low : o+lo ≤ n) (high : n ≤ o+hi) (full : n ≤ 4004000) :
    CoreBounded 121397 n :=
  bounded_of_cropped_basis (P := P) (qs := 2001) (B := 4004000) (rows := cappedRows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors capped_valid_rows capped_shift_bound crop cover low high full

#print axioms from_four_window
#print axioms join_capped_four
end A154258.SegmentedPrimeCover
