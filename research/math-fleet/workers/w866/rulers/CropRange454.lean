import Rulers08
import Rulers09
import Rulers10

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q463d37c191, 7, 6129⟩,
  ⟨q463d37c191, 7, 6129⟩,
  ⟨q463d37c191, 7, 6129⟩,
  ⟨q463d37c191, 1, 1752⟩,
  ⟨q463d37c191, 1, 1752⟩,
  ⟨q463d37c191, 1, 1752⟩,
  ⟨q463d37c191, 1, 1752⟩,
  ⟨q463d37c191, 1, 1752⟩,
  ⟨q463d37c191, 1, 1752⟩,
  ⟨q463d37c191, 0, 0⟩,
  ⟨q467d1c87, 3, 3585⟩,
  ⟨q479d11c421, 11, 11442⟩,
  ⟨q479d11c421, 10, 10837⟩,
  ⟨q479d11c421, 9, 10375⟩,
  ⟨q479d11c421, 9, 10375⟩,
  ⟨q479d11c421, 9, 10375⟩,
  ⟨q479d11c421, 9, 10375⟩,
  ⟨q487d37c54, 10, 11967⟩,
  ⟨q487d37c54, 9, 11349⟩,
  ⟨q487d37c54, 9, 11349⟩]

theorem cropRange454 : ∀ m : ℕ, 454 ≤ m → m < 474 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 454 (by decide +kernel)

end W866.SidonCrops
