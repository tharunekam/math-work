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
theorem singleton_3_0 : ∀ c : Fin 6, (3 : Fin 6) ≠ c → (0 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 3 0 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_3_1 : ∀ c : Fin 6, (3 : Fin 6) ≠ c → (1 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 3 1 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_3_2 : ∀ c : Fin 6, (3 : Fin 6) ≠ c → (2 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 3 2 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_3_4 : ∀ c : Fin 6, (3 : Fin 6) ≠ c → (4 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 3 4 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_3_5 : ∀ c : Fin 6, (3 : Fin 6) ≠ c → (5 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 3 5 c u v w := by
  unfold trial
  decide +kernel
end Erdos132.ElevenHexTrials
#print axioms Erdos132.ElevenHexTrials.singleton_3_0
#print axioms Erdos132.ElevenHexTrials.singleton_3_1
#print axioms Erdos132.ElevenHexTrials.singleton_3_2
#print axioms Erdos132.ElevenHexTrials.singleton_3_4
#print axioms Erdos132.ElevenHexTrials.singleton_3_5
