import CappedAxisMasks

namespace Erdos132.CappedAxisMasks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Finite bounds concern chord indices, allowing the two tables to be checked
with the kernel alone over the original normalized squared-distance words. -/
theorem hex_entries : ∀ a b : Fin 15, agrees .hex a.val b.val = true := by decide +kernel
theorem hept_entries : ∀ a b : Fin 21, agrees .hept a.val b.val = true := by decide +kernel

theorem hex_parallel (a b : Fin 15) :
    parallel .hex (pair .hex a.val).1 (pair .hex a.val).2
        (pair .hex b.val).1 (pair .hex b.val).2 ↔ bit .hex a.val b.val = true :=
  sound .hex a.val b.val (hex_entries a b)

theorem hept_parallel (a b : Fin 21) :
    parallel .hept (pair .hept a.val).1 (pair .hept a.val).2
        (pair .hept b.val).1 (pair .hept b.val).2 ↔ bit .hept a.val b.val = true :=
  sound .hept a.val b.val (hept_entries a b)

end Erdos132.CappedAxisMasks
#print axioms Erdos132.CappedAxisMasks.hex_parallel
#print axioms Erdos132.CappedAxisMasks.hept_parallel
