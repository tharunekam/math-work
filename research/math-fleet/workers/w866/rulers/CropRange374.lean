import Rulers05
import Rulers06

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q379d1c322, 5, 5191⟩,
  ⟨q379d1c322, 3, 2891⟩,
  ⟨q379d1c322, 3, 2891⟩,
  ⟨q379d1c322, 2, 1863⟩,
  ⟨q379d1c322, 1, 959⟩,
  ⟨q379d1c322, 0, 0⟩,
  ⟨q383d1c256, 3, 2400⟩,
  ⟨q383d1c256, 2, 1905⟩,
  ⟨q383d1c256, 1, 365⟩,
  ⟨q383d1c256, 0, 0⟩,
  ⟨q397d37c319, 7, 8153⟩,
  ⟨q397d37c319, 7, 8153⟩,
  ⟨q397d37c319, 7, 8153⟩,
  ⟨q397d37c319, 7, 8153⟩,
  ⟨q397d37c319, 7, 8153⟩,
  ⟨q397d37c319, 7, 8153⟩,
  ⟨q397d37c319, 7, 8153⟩,
  ⟨q397d37c319, 6, 6821⟩,
  ⟨q397d37c319, 3, 5178⟩,
  ⟨q397d37c319, 3, 5178⟩]

theorem cropRange374 : ∀ m : ℕ, 374 ≤ m → m < 394 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 374 (by decide +kernel)

end W866.SidonCrops
