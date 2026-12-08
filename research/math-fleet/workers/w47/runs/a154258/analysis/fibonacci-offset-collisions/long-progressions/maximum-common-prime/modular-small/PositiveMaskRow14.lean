import PositiveMaskData
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.MaximumCommonPrime.Positive
theorem positive_row_14 : (List.range 46).all (entryB 14) = true := by decide +kernel
#print axioms positive_row_14
end A154258.MaximumCommonPrime.Positive
