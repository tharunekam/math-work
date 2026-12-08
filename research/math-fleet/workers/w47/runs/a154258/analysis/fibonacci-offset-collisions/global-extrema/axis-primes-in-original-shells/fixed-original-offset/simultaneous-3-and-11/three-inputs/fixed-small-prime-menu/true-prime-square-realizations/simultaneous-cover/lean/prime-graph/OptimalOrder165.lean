import ElementaryOrder
import OptimalOrder001
import OptimalOrder164

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_86877162374719618362791007684113 : Nat.Prime 86877162374719618362791007684113 := by
  apply prime_from_factor_list (F:=86877162374719618362791007684112) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,5429822648419976147674437980257] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5429822648419976147674437980257
  · exact power_one (lowBits 109 86877162374719618362791007684112) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 86877162374719618362791007684113, ((3 : ZMod 86877162374719618362791007684113)^(86877162374719618362791007684112/2)-1)*v=1 :=
      unit_check 86877162374719618362791007684113 3 (86877162374719618362791007684112/2) 43438581187359809181395503842056 (lowBits 109 (86877162374719618362791007684112/2)) (by decide +kernel) (by decide +kernel)
    have check_5429822648419976147674437980257 : ∃ v : ZMod 86877162374719618362791007684113, ((3 : ZMod 86877162374719618362791007684113)^(86877162374719618362791007684112/5429822648419976147674437980257)-1)*v=1 :=
      unit_check 86877162374719618362791007684113 3 (86877162374719618362791007684112/5429822648419976147674437980257) 41206572144041054800729799261890 (lowBits 109 (86877162374719618362791007684112/5429822648419976147674437980257)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_5429822648419976147674437980257

#print axioms prime_86877162374719618362791007684113
end A154258.OptimalPrimeGraph
