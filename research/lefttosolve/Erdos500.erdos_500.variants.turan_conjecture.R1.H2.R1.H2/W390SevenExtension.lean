import W390SevenLinks76983
import W390SevenLinks76985
import W390SevenLinks77021
import W390SevenLinks77135
import W390SevenLinks78593

namespace W390SevenStats

theorem extension_nonneg {h l : ℕ} (base : h ∈ exceptional) (bound : l < 2^15)
    (ok : linkEligible h l = true) : 0 ≤ sevenWeight h l := by
  simp only [exceptional, List.mem_cons, List.not_mem_nil, or_false] at base
  rcases base with rfl | rfl | rfl | rfl | rfl
  · exact extension_of_blocks links_76983 bound ok
  · exact extension_of_blocks links_76985 bound ok
  · exact extension_of_blocks links_77021 bound ok
  · exact extension_of_blocks links_77135 bound ok
  · exact extension_of_blocks links_78593 bound ok

end W390SevenStats
