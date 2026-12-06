import Rulers02
import Rulers03

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q337d1c222, 3, 3737⟩,
  ⟨q347d7c48, 12, 9260⟩,
  ⟨q347d7c48, 11, 9042⟩,
  ⟨q347d7c48, 10, 8223⟩,
  ⟨q347d7c48, 9, 7620⟩,
  ⟨q347d7c48, 8, 6596⟩,
  ⟨q347d7c48, 7, 6486⟩,
  ⟨q347d7c48, 6, 6339⟩,
  ⟨q347d7c48, 5, 5954⟩,
  ⟨q359d13c66, 8, 5547⟩,
  ⟨q359d13c66, 7, 5145⟩,
  ⟨q359d13c66, 6, 4700⟩,
  ⟨q359d13c66, 6, 4700⟩,
  ⟨q359d13c66, 5, 3653⟩,
  ⟨q359d13c66, 3, 2496⟩,
  ⟨q359d13c66, 3, 2496⟩,
  ⟨q359d13c66, 5, 3653⟩,
  ⟨q359d13c66, 7, 5145⟩,
  ⟨q359d13c66, 6, 4700⟩,
  ⟨q359d13c66, 6, 4700⟩]

theorem cropRange334 : ∀ m : ℕ, 334 ≤ m → m < 354 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 334 (by decide +kernel)

end W866.SidonCrops
