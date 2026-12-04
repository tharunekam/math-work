import BandProduct

set_option maxHeartbeats 150000


/-! A 33-column word of two-bit symbols retains every physical overhang cell. -/
namespace CapDP.BandProduct
open OMA.S_oeis_a214294 Packing33Pilot CapDP.InterfaceProjection
open CapDP.BandChart CapDP.PhysicalImage CapDP.SymbolicImage

def decodeColumn (k : Nat) (d : PairDigit) : Finset Nat :=
  ((Finset.range 2).filter (fun offset => d.val.testBit offset=true)).image (fun offset => k+offset)

theorem decode_actual (F : Family) (k c : Nat) :
    decodeColumn k (inputDigit F k c)=actualMask F k c := by
  ext r
  constructor
  · intro hit
    obtain ⟨d,member,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨small,bit⟩ := Finset.mem_filter.mp member
    have bd := Finset.mem_range.mp small
    interval_cases d
    · exact of_decide_eq_true (by simpa only [inputDigit,pair_low,Nat.add_zero] using bit)
    · exact of_decide_eq_true (by simpa only [inputDigit,pair_high] using bit)
  · intro hit
    have lo := ((mem_actualMask ..).mp hit).2
    have hi := overhang_bound ((mem_actualMask ..).mp hit).1
    rcases (show r=k ∨ r=k+1 by omega) with rfl|rfl
    · refine Finset.mem_image.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),?_⟩,by omega⟩
      rw [inputDigit,pair_low,decide_eq_true_eq]
      exact hit
    · refine Finset.mem_image.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),?_⟩,rfl⟩
      rw [inputDigit,pair_high,decide_eq_true_eq]
      exact hit

theorem decode_word (F : Family) (k n c : Nat) :
    (maskWord F k n c).map (decodeColumn k)=maskColumns F k n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change decodeColumn k (inputDigit F k c) :: (maskWord F k n (c+1)).map (decodeColumn k) =
      actualMask F k c :: maskColumns F k n (c+1)
    rw [decode_actual,ih]

theorem physical_masks_of_equal_word {F : Family} {k : Nat} {other : List PairDigit}
    (same : maskWord F k 33 0=other) :
    maskColumns F k 33 0=other.map (decodeColumn k) := by rw [←same,decode_word]

end CapDP.BandProduct
