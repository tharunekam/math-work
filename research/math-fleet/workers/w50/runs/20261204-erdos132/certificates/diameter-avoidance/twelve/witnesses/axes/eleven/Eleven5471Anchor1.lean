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
theorem singleton_1_0 : ∀ c : Fin 6, (1 : Fin 6) ≠ c → (0 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 1 0 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_1_2 : ∀ c : Fin 6, (1 : Fin 6) ≠ c → (2 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 1 2 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_1_3 : ∀ c : Fin 6, (1 : Fin 6) ≠ c → (3 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 1 3 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_1_4 : ∀ c : Fin 6, (1 : Fin 6) ≠ c → (4 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 1 4 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_1_5 : ∀ c : Fin 6, (1 : Fin 6) ≠ c → (5 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 1 5 c u v w := by
  unfold trial
  decide +kernel
end Erdos132.ElevenHexTrials
#print axioms Erdos132.ElevenHexTrials.singleton_1_0
#print axioms Erdos132.ElevenHexTrials.singleton_1_2
#print axioms Erdos132.ElevenHexTrials.singleton_1_3
#print axioms Erdos132.ElevenHexTrials.singleton_1_4
#print axioms Erdos132.ElevenHexTrials.singleton_1_5
