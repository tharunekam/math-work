import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TwentyCRT
import FleetResearch.W23.A401119.AgreementSieve
import FleetResearch.W23.A401119.DyadicFullParity
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def twentyAgreementShift : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 11
  | 3 => 2
  | 4 => 15
  | 5 => 2
  | 6 => 12
  | 7 => 15
  | 8 => 19
  | _ => 7

theorem twenty_agreement_numeric_inputs : ∀ i : Fin 10,
    let d := twentyRefExponent (1288+i.val)
    let k := twentyAgreementShift i.val
    let g := Nat.gcd (max d (2^k) - min d (2^k)) (2^20-1)
    d≠0 ∧ (2^20-1)*4 < (g+1)*g := by decide +kernel

theorem twenty_agreement_tail_excluded {i : ℕ} (h0 : 1288≤i) (h1 : i<1298) :
    diffUnif 20 (twentyRefExponent i)≠4 := by
  let j : Fin 10 := ⟨i-1288,by omega⟩
  have he : 1288+j.val=i := by dsimp [j]; omega
  have h := twenty_agreement_numeric_inputs j
  rw [he] at h
  exact frobenius_agreement_exclusion (by decide) h.1 (twentyAgreementShift j.val) h.2

theorem twenty_signed_square_25559_excluded : diffUnif 20 25559≠4 := by
  intro h
  have hs : diffUnif 20 587201=diffUnif 20 25559 :=
    diffUnif_shift_mod 20 25559 6 (by decide) (by decide) (by decide)
  have hsign := direction_normalized_modular_sign (m:=10) (d:=587201)
    (by decide) (by decide) (Or.inl (by decide)) (le_of_eq (hs.trans h))
  exact (by decide : ¬(587201%(2^10+1)=1 ∨ 587201%(2^10+1)=2^10)) hsign

theorem twenty_final_reference_excluded : diffUnif 20 (twentyRefExponent 1298)≠4 := by
  rw [show twentyRefExponent 1298=25559 by decide +kernel]
  exact twenty_signed_square_25559_excluded

end MathFleet.W23.A401119
