import Stride24Data
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.ProgressionOccupancy
theorem checked3 : ∀ i : Fin 4, ∀ j k l : Fin 24, checked (12+i.val) j.val k.val l.val := by decide +kernel
#print axioms checked3
end A154258.ProgressionOccupancy
