import E19KernelSort

namespace E19KernelSortExample

theorem original_seven :
    ([4,5,6,1,3,2,0] : List Nat).mergeSort (· ≤ ·) = [0,1,2,3,4,5,6] := by
  rw [← E19KernelSort.sort_eq]
  decide +kernel

theorem repeated_values :
    ([3,1,3,0,2,2] : List Nat).mergeSort (· ≤ ·) = [0,1,2,2,3,3] := by
  rw [← E19KernelSort.sort_eq]
  decide +kernel

end E19KernelSortExample
#print axioms E19KernelSortExample.original_seven
#print axioms E19KernelSortExample.repeated_values
