import Rulers01
import Rulers02

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q317d1c109, 3, 2379⟩,
  ⟨q331d19c320, 13, 8673⟩,
  ⟨q331d19c320, 12, 8416⟩,
  ⟨q331d19c320, 11, 7517⟩,
  ⟨q331d19c320, 13, 8673⟩,
  ⟨q331d19c320, 12, 8416⟩,
  ⟨q331d19c320, 11, 7517⟩,
  ⟨q331d7c0, 8, 6861⟩,
  ⟨q331d19c320, 6, 4168⟩,
  ⟨q331d19c320, 5, 3462⟩,
  ⟨q331d19c320, 4, 2964⟩,
  ⟨q331d19c320, 3, 2558⟩,
  ⟨q331d19c320, 2, 2307⟩,
  ⟨q331d19c320, 2, 2307⟩,
  ⟨q331d19c320, 3, 2558⟩,
  ⟨q331d19c320, 2, 2307⟩,
  ⟨q331d19c320, 1, 945⟩,
  ⟨q337d1c222, 5, 5255⟩,
  ⟨q337d1c222, 5, 5255⟩,
  ⟨q337d1c222, 4, 4439⟩]

theorem cropRange314 : ∀ m : ℕ, 314 ≤ m → m < 334 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 314 (by decide +kernel)

end W866.SidonCrops
