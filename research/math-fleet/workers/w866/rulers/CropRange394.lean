import Rulers06
import Rulers07

namespace W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def cuts : List Cut := [
  ⟨q397d37c319, 3, 5178⟩,
  ⟨q409d37c218, 10, 8154⟩,
  ⟨q409d37c218, 10, 8154⟩,
  ⟨q409d37c218, 8, 7390⟩,
  ⟨q409d37c218, 8, 7390⟩,
  ⟨q409d37c218, 8, 7390⟩,
  ⟨q409d37c218, 8, 7390⟩,
  ⟨q409d37c218, 8, 7390⟩,
  ⟨q409d37c218, 4, 2599⟩,
  ⟨q409d37c218, 3, 2032⟩,
  ⟨q409d37c218, 1, 842⟩,
  ⟨q409d37c218, 1, 842⟩,
  ⟨q409d37c218, 0, 0⟩,
  ⟨q409d37c218, 0, 0⟩,
  ⟨q409d37c218, 1, 842⟩,
  ⟨q409d37c218, 0, 0⟩,
  ⟨q419d23c346, 4, 2369⟩,
  ⟨q419d23c346, 2, 1295⟩,
  ⟨q419d23c346, 1, 843⟩,
  ⟨q419d23c346, 2, 1295⟩]

theorem cropRange394 : ∀ m : ℕ, 394 ≤ m → m < 414 →
    m ≤ capacity ((m-1)^2-811) :=
  checks_sound 811 cuts 394 (by decide +kernel)

end W866.SidonCrops
