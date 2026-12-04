import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.WitnessLift
import FleetResearch.W23.A401119.Phi25Kasami
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def phi25NegativeRep (i : Fin 4) : ℕ := ![13, 4033, 645277, 629197] i

def phi25NegativeWord (p : Fin 4 × Fin 20) : ℕ :=
  (2 ^ p.2.val * phi25NegativeRep p.1) % 1048575

def phi25NegativeResidues : Finset ℕ := Finset.univ.image phi25NegativeWord

set_option maxRecDepth 3000 in
theorem phi25_negative_card : phi25NegativeResidues.card = 80 := by decide +kernel

set_option maxRecDepth 3000 in
theorem phi25_negative_word_certificate : ∀ p : Fin 4 × Fin 20,
    phi25NegativeWord p ≠ 0 ∧
      ((phi25NegativeWord p = (2 ^ p.2.val * 13) % 1048575 ∨
        (phi25NegativeWord p * 13) % 1048575 = 2 ^ p.2.val) ∨
       (phi25NegativeWord p = (2 ^ p.2.val * 4033) % 1048575 ∨
        (phi25NegativeWord p * 4033) % 1048575 = 2 ^ p.2.val)) := by decide +kernel

theorem phi25_eighty_residues_excluded {n d : ℕ} (hn : n ≠ 0) (ht : 20 ∣ n)
    (hd : d ≠ 0) (hmem : d % 1048575 ∈ phi25NegativeResidues) :
    4 < diffUnif n d := by
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
  have hcert := phi25_negative_word_certificate p
  rw [hp] at hcert
  obtain ⟨hpos, ih | ih⟩ := hcert
  · exact lt_of_lt_of_le four_lt_diffUnif_twenty_13
      (witness_lifts_through_subfield_symmetries (t := 20) (r := 13) (j := p.2.val)
        (by decide) hn ht hd hpos (by decide) p.2.isLt ih (le_refl _))
  · exact lt_of_lt_of_le four_lt_diffUnif_twenty_4033
      (witness_lifts_through_subfield_symmetries (t := 20) (r := 4033) (j := p.2.val)
        (by decide) hn ht hd hpos (by decide) p.2.isLt ih (le_refl _))

end MathFleet.W23.A401119
