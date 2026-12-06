import Rulers08

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 4, 6204⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 4, 6204⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 4, 6204⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 2, 4243⟩,
  ⟨q449d17c190, 1, 1689⟩,
  ⟨q449d17c190, 0, 0⟩,
  ⟨q463d37c191, 10, 8341⟩,
  ⟨q463d37c191, 10, 8341⟩,
  ⟨q463d37c191, 10, 8341⟩,
  ⟨q463d37c191, 7, 6129⟩]

theorem cropRange434 : ∀ m : ℕ, 434 ≤ m → m < 454 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 434 (by decide +kernel)

end W866.SidonCrops
