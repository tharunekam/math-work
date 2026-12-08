module
prelude
public import SegmentSieveCore
public import CappedFourRows

public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits A154258.Bits.Cert4004000 A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

@[expose] def CappedFourInput (n : Nat) : Prop :=
  ∃ o lo hi flags : Nat, flags = (P >>> o) &&& (2^(hi+1)-1) ∧
    coverTest flags lo hi cappedRows = true ∧ o+lo ≤ n ∧ n ≤ o+hi ∧ n ≤ 4004000

@[expose] def CappedFourRange (a b : Nat) : Prop :=
  ∀ n, a ≤ n → n ≤ b → CappedFourInput n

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
    CappedFourInput n :=
  ⟨o,lo,hi,flags,crop,cover,low,high,full⟩

#print axioms from_four_window
#print axioms join_capped_four
end A154258.SegmentedPrimeCover
