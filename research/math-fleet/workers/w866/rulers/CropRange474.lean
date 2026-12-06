import Rulers10

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q487d37c54, 10, 11967⟩,
  ⟨q487d37c54, 9, 11349⟩,
  ⟨q487d37c54, 10, 11967⟩,
  ⟨q487d37c54, 10, 11967⟩,
  ⟨q487d37c54, 9, 11349⟩,
  ⟨q487d37c54, 8, 8019⟩,
  ⟨q487d37c54, 7, 6826⟩,
  ⟨q487d37c54, 3, 4279⟩,
  ⟨q487d37c54, 5, 4781⟩,
  ⟨q487d37c54, 4, 4519⟩,
  ⟨q487d37c54, 3, 4279⟩,
  ⟨q487d37c54, 2, 2009⟩,
  ⟨q487d37c54, 1, 942⟩,
  ⟨q487d37c54, 0, 0⟩,
  ⟨q499d17c8, 4, 2792⟩,
  ⟨q499d17c8, 0, 0⟩,
  ⟨q499d17c8, 2, 1823⟩,
  ⟨q499d17c8, 2, 1823⟩,
  ⟨q499d17c8, 0, 0⟩,
  ⟨q499d17c8, 0, 0⟩]

theorem cropRange474 : ∀ m : ℕ, 474 ≤ m → m < 494 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 474 (by decide +kernel)

end W866.SidonCrops
