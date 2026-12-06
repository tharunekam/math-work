import Exact90Composition
import CountTransfer
import SharpWitness90Finset
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1

namespace Erdos142Interval90.Exact90

theorem registered :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1.H1 := by
  intro T inside free
  exact FourAP90.intervalBound_of_count (n := 90) (b := 40) (fun _ h => upper90 h) T inside free

theorem sharp :
    (∃ T : Finset ℕ, T ⊆ Finset.Icc 1 90 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧ T.card = 40) ∧
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 → T.card ≤ 40) :=
  ⟨FourAP90.sharp_example, registered⟩

end Erdos142Interval90.Exact90
