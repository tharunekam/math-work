import PositiveSmallData
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.MaximumCommonPrime.Positive
theorem block_7 : ∀ a : Fin 7, ∀ j : Fin 46, Entry (49+a.val) j.val := by decide +kernel
#print axioms block_7
end A154258.MaximumCommonPrime.Positive
