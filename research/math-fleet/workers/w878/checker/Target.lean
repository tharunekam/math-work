import MaskSeed
import TailCatalogue
import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1

namespace Cage70.Checker
open Erdos64Cage35 Erdos64Cage35.TailCatalogue
open CageWitness.Examples

/-- A certificate for each of the 22 root masks suffices for the exact registered target. -/
theorem target_of_certificates (cert : Fin 22 → Cert)
    (checked : ∀ k, checkFrom b c (cert k) (seed (rep k) true) (seed (rep k) false) = true) :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro R rows cols pair sq _columns
  have h : ValidInc 35 R := ⟨rows, cols, pair, sq⟩
  obtain ⟨σ, τ, k, hs, ht, hm⟩ := normalizeInCatalogue h
  exact supports_of_relabel σ τ (classify_mask (rep k) hs ht hm (cert k) (checked k))

end Cage70.Checker
#print axioms Cage70.Checker.target_of_certificates
