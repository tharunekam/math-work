import Rulers07
import Rulers08

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q419d23c346, 4, 2369⟩,
  ⟨q419d23c346, 3, 1419⟩,
  ⟨q419d23c346, 2, 1295⟩,
  ⟨q419d23c346, 1, 843⟩,
  ⟨q419d23c346, 0, 0⟩,
  ⟨q419d23c346, 0, 0⟩,
  ⟨q433d17c278, 13, 12215⟩,
  ⟨q433d17c278, 12, 11882⟩,
  ⟨q433d17c278, 11, 11552⟩,
  ⟨q433d17c278, 10, 10860⟩,
  ⟨q433d17c278, 9, 10683⟩,
  ⟨q433d17c278, 8, 10223⟩,
  ⟨q433d17c278, 7, 9785⟩,
  ⟨q433d17c278, 6, 7895⟩,
  ⟨q433d17c278, 5, 5856⟩,
  ⟨q433d17c278, 4, 5519⟩,
  ⟨q433d17c278, 3, 5129⟩,
  ⟨q433d17c278, 2, 2944⟩,
  ⟨q449d17c190, 3, 6011⟩,
  ⟨q449d17c190, 3, 6011⟩]

theorem cropRange414 : ∀ m : ℕ, 414 ≤ m → m < 434 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 414 (by decide +kernel)

end W866.SidonCrops
