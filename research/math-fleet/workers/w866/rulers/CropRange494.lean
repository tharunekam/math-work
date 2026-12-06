import Rulers10
import Rulers11

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q499d17c8, 4, 2792⟩,
  ⟨q499d17c8, 3, 2335⟩,
  ⟨q499d17c8, 2, 1823⟩,
  ⟨q499d17c8, 1, 291⟩,
  ⟨q499d17c8, 0, 0⟩,
  ⟨q499d17c8, 0, 0⟩,
  ⟨q509d7c80, 5, 5915⟩,
  ⟨q509d7c80, 5, 5915⟩,
  ⟨q509d7c80, 5, 5915⟩,
  ⟨q509d7c80, 5, 5915⟩,
  ⟨q509d7c80, 5, 5915⟩,
  ⟨q509d7c80, 0, 0⟩,
  ⟨q509d7c80, 2, 1684⟩,
  ⟨q509d7c80, 2, 1684⟩,
  ⟨q509d7c80, 0, 0⟩,
  ⟨q509d7c80, 0, 0⟩,
  ⟨q523d7c193, 13, 12452⟩,
  ⟨q523d7c193, 12, 12280⟩,
  ⟨q523d7c193, 11, 10670⟩,
  ⟨q523d7c193, 10, 9790⟩]

theorem cropRange494 : ∀ m : ℕ, 494 ≤ m → m < 514 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 494 (by decide +kernel)

end W866.SidonCrops
