module
prelude
public import CroppedBitBasis
public import CappedFourWindow
import FourMFactorCheck
import Init.RCases

public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits A154258.Bits.Cert4004000 A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem bounded_from_capped_four {n : Nat} (proof : CappedFourInput n) : CoreBounded 121397 n := by
  obtain ⟨o,lo,hi,flags,crop,cover,low,high,full⟩ := proof
  exact bounded_of_cropped_basis (cap := 121397) (P := P) (qs := 2001) (B := 4004000)
    (n := n) (origin := o) (flags := flags) (lo := lo) (hi := hi) (rows := cappedRows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors capped_valid_rows capped_shift_bound crop cover low high full

#print axioms bounded_from_capped_four
end A154258.SegmentedPrimeCover
