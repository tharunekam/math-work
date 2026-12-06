import Rulers03
import Rulers04
import Rulers05

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q359d13c66, 5, 3653⟩,
  ⟨q359d13c66, 3, 2496⟩,
  ⟨q359d13c66, 3, 2496⟩,
  ⟨q359d13c66, 1, 561⟩,
  ⟨q359d13c66, 0, 0⟩,
  ⟨q359d13c66, 0, 0⟩,
  ⟨q367d11c88, 7, 5767⟩,
  ⟨q367d13c187, 6, 5304⟩,
  ⟨q367d13c187, 5, 5068⟩,
  ⟨q367d13c187, 4, 4667⟩,
  ⟨q367d13c187, 3, 3367⟩,
  ⟨q367d13c187, 1, 2831⟩,
  ⟨q367d13c187, 1, 2831⟩,
  ⟨q379d1c322, 11, 8636⟩,
  ⟨q379d1c322, 11, 8636⟩,
  ⟨q379d1c322, 7, 6624⟩,
  ⟨q379d1c322, 7, 6624⟩,
  ⟨q379d1c322, 7, 6624⟩,
  ⟨q379d1c322, 7, 6624⟩,
  ⟨q379d1c322, 6, 5878⟩]

theorem cropRange354 : ∀ m : ℕ, 354 ≤ m → m < 374 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 354 (by decide +kernel)

end W866.SidonCrops
