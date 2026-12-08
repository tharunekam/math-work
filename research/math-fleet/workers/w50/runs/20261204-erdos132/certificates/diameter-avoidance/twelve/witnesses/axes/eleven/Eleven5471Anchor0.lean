module
prelude
public import Eleven5471Arithmetic
import all Eleven5471Arithmetic
import all Init.Data.List.BasicAux
@[expose] public section
namespace Erdos132.ElevenHexTrials
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem singleton_0_1 : ∀ c : Fin 6, (0 : Fin 6) ≠ c → (1 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 0 1 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_0_2 : ∀ c : Fin 6, (0 : Fin 6) ≠ c → (2 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 0 2 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_0_3 : ∀ c : Fin 6, (0 : Fin 6) ≠ c → (3 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 0 3 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_0_4 : ∀ c : Fin 6, (0 : Fin 6) ≠ c → (4 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 0 4 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_0_5 : ∀ c : Fin 6, (0 : Fin 6) ≠ c → (5 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 0 5 c u v w := by
  unfold trial
  decide +kernel
end Erdos132.ElevenHexTrials
#print axioms Erdos132.ElevenHexTrials.singleton_0_1
#print axioms Erdos132.ElevenHexTrials.singleton_0_2
#print axioms Erdos132.ElevenHexTrials.singleton_0_3
#print axioms Erdos132.ElevenHexTrials.singleton_0_4
#print axioms Erdos132.ElevenHexTrials.singleton_0_5
