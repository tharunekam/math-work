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
theorem singleton_5_0 : ∀ c : Fin 6, (5 : Fin 6) ≠ c → (0 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 5 0 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_5_1 : ∀ c : Fin 6, (5 : Fin 6) ≠ c → (1 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 5 1 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_5_2 : ∀ c : Fin 6, (5 : Fin 6) ≠ c → (2 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 5 2 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_5_3 : ∀ c : Fin 6, (5 : Fin 6) ≠ c → (3 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 5 3 c u v w := by
  unfold trial
  decide +kernel

theorem singleton_5_4 : ∀ c : Fin 6, (5 : Fin 6) ≠ c → (4 : Fin 6) ≠ c → ∀ u v w : Fin 3, trial 5 4 c u v w := by
  unfold trial
  decide +kernel
end Erdos132.ElevenHexTrials
#print axioms Erdos132.ElevenHexTrials.singleton_5_0
#print axioms Erdos132.ElevenHexTrials.singleton_5_1
#print axioms Erdos132.ElevenHexTrials.singleton_5_2
#print axioms Erdos132.ElevenHexTrials.singleton_5_3
#print axioms Erdos132.ElevenHexTrials.singleton_5_4
