import EvenDeletionTransfer

namespace Erdos132.HereditarySpectrum

open Finset Erdos132.PlanarGram Erdos132.NineTenReduction
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- On an even set, the existence of m distances after every one-site deletion
rules out saturation by a unique rare diameter. -/
theorem even_of_deletions (A : Finset Plane) (m : ℕ) (hm : 3 ≤ m)
    (size : A.card = 2*m)
    (large : ∀ x ∈ A, m ≤ (spectrum (A.erase x)).card) :
    2 ≤ (rareDistances A).card := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have many : m ≤ (spectrum A).card :=
    (large x hx).trans (Finset.card_le_card (spectrum_mono (Finset.erase_subset x A)))
  apply Erdos132.EvenDeletionTransfer.even_of_balanced_deletions A m hm size many
  intro v hv _ small _
  have lower := large v hv
  omega

/-- A hereditary lower bound on any smaller fixed number of sites is enough. -/
theorem even_of_subset_spectra (A : Finset Plane) (m k : ℕ) (hm : 3 ≤ m)
    (size : A.card = 2*m) (room : k < 2*m)
    (large : ∀ T ⊆ A, T.card = k → m ≤ (spectrum T).card) :
    2 ≤ (rareDistances A).card := by
  classical
  apply even_of_deletions A m hm size
  intro v hv
  have cap : k ≤ (A.erase v).card := by
    rw [Finset.card_erase_of_mem hv]
    omega
  obtain ⟨T,sub,hT⟩ := Finset.exists_subset_card_eq cap
  exact (large T (sub.trans (Finset.erase_subset v A)) hT).trans
    (Finset.card_le_card (spectrum_mono sub))

theorem eighteen_of_fifteen (A : Finset Plane) (size : A.card = 18)
    (large : ∀ T ⊆ A, T.card = 15 → 9 ≤ (spectrum T).card) :
    2 ≤ (rareDistances A).card :=
  even_of_subset_spectra A 9 15 (by decide) size (by decide) large

#print axioms even_of_deletions
#print axioms even_of_subset_spectra
#print axioms eighteen_of_fifteen
end Erdos132.HereditarySpectrum
