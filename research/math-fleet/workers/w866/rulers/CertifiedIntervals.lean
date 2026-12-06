import CropRange314
import CropRange334
import CropRange354
import CropRange374
import CropRange394
import CropRange414
import CropRange434
import CropRange454
import CropRange474
import CropRange494

namespace W866.SidonCrops

theorem all_sizes (m : ℕ) (low : 314 ≤ m) (high : m ≤ 513) :
    m ≤ capacity ((m-1)^2-811) := by
  by_cases h334 : m < 334
  · exact cropRange314 m (by omega) h334
  by_cases h354 : m < 354
  · exact cropRange334 m (by omega) h354
  by_cases h374 : m < 374
  · exact cropRange354 m (by omega) h374
  by_cases h394 : m < 394
  · exact cropRange374 m (by omega) h394
  by_cases h414 : m < 414
  · exact cropRange394 m (by omega) h414
  by_cases h434 : m < 434
  · exact cropRange414 m (by omega) h434
  by_cases h454 : m < 454
  · exact cropRange434 m (by omega) h454
  by_cases h474 : m < 474
  · exact cropRange454 m (by omega) h474
  by_cases h494 : m < 494
  · exact cropRange474 m (by omega) h494
  exact cropRange494 m (by omega) (by omega)

theorem strengthened (N : ℕ) (low : 97158 ≤ N) (high : N ≤ 262357) :
    (N+811).sqrt+1 ≤ capacity N := by
  apply interval_of_sizes (lo := 313) (hi := 513)
  · exact all_sizes
  · norm_num at * <;> omega
  · norm_num at * <;> omega

theorem continuation (N : ℕ) (low : 97964 ≤ N) (high : N ≤ 263163) :
    (N+5).sqrt+1 ≤ capacity N := by
  apply interval_of_sizes (lo := 313) (hi := 513)
  · intro m hl hr
    exact (all_sizes m hl hr).trans (capacity_mono (by omega))
  · norm_num at * <;> omega
  · norm_num at * <;> omega

end W866.SidonCrops
