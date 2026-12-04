import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SubfieldProjection
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem four_unit_dichotomy : ∀ i : Fin 15, i.val.gcd 15=1 →
    (∃ j : Fin 4, i.val=2^j.val) ∨ orbit 4 i.val = orbit 4 14 := by decide +kernel

theorem dimension_four_exact : a 4 = 1 := by
  classical
  apply le_antisymm _ (one_le_a (by decide) (by decide))
  let S := ((Finset.Icc 1 (2^4-2)).filter
    (fun d => Nat.gcd d (2^4-1)=1 ∧ diffUnif 4 d=4)).image (orbit 4)
  have hs : S ⊆ {orbit 4 14} := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
    have hlt : d < 15 := by have hh := (Finset.mem_Icc.mp hr).2; omega
    rcases four_unit_dichotomy ⟨d,hlt⟩ hc with hj | he
    · obtain ⟨j,hj⟩ := hj
      change d=2^j.val at hj
      rw [hj,diffUnif_frobenius_exponent 4 j.val (by decide)] at hf
      omega
    · exact Finset.mem_singleton.mpr he
  change S.card ≤ 1
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

theorem unique_mod_fifteen_for_all_four_dimensions {n d : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 4 (d%15) = orbit 4 14 :=
  unique_subfield_forces_inverse_orbit (by decide) hn (by decide) h4 dimension_four_exact hd

theorem minus_one_mod_fifteen_for_all_four_dimensions {n d : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e ∈ orbit n d, ∃ u : ℕ, e+1=15*u :=
  unique_even_subfield_normal_form (by decide) hn (by decide) h4 dimension_four_exact hd

end MathFleet.W23.A401119
