import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TwentyCRT
import FleetResearch.W23.A401119.TenField
import FleetResearch.W23.A401119.Orbit
import Mathlib

/-! The pointwise and global finite census implications. The three inputs
are the separately certified 10- and 4-dimensional residue restrictions
and the explicit 1299 negative cases; no positivity is inferred from a
missing witness. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def twentySurvivingOrbits : Finset (Finset ℕ) :=
  {orbit 20 983039, orbit 20 1057, orbit 20 370027}

theorem twenty_surviving_orbit_count : twentySurvivingOrbits.card=3 := by decide +kernel

theorem twenty_pointwise_from_verified_classes {d : ℕ}
    (hd : d∈(Finset.Icc 1 (2^20-2)).filter (fun j => Nat.gcd j (2^20-1)=1 ∧ diffUnif 20 j=4))
    (h10 : tenGoodBit (d%1023)=true) (h4 : d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14)
    (hneg : ∀ i<1299, diffUnif 20 (twentyRefExponent i)≠4) :
    orbit 20 d∈twentySurvivingOrbits := by
  have ⟨hr,hc,hδ⟩ := Finset.mem_filter.mp hd
  obtain ⟨e,he,alt⟩ := twenty_normalized_lift_coverage h10 h4 hc
  rcases alt with hp | ⟨i,hi,k,hk,he0,hr0,hs⟩
  · have horb := (orbit_eq_of_mem (by decide : 0<20) he).symm
    change e=983039 ∨ e=1057 ∨ e=370027 at hp
    rcases hp with rfl|rfl|rfl
    · simp only [twentySurvivingOrbits,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inl horb
    · simp only [twentySurvivingOrbits,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inr (Or.inl horb)
    · simp only [twentySurvivingOrbits,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inr (Or.inr horb)
  · have htransport := diffUnif_eq_of_frobenius_or_inverse_residue (t:=20)
      (by decide) he0 hr0 hk hs
    obtain ⟨s,_,hey⟩ := Finset.mem_image.mp he
    have hd0 : d≠0 := by have hp := (Finset.mem_Icc.mp hr).1; omega
    have hsame : diffUnif 20 e=diffUnif 20 d := by
      rw [← hey] at he0 ⊢
      exact diffUnif_shift_mod 20 d s (by decide) hd0 he0
    exact False.elim (hneg i hi (htransport.symm.trans (hsame.trans hδ)))

theorem twenty_count_upper_from_verified_classes
    (hproj : ∀ d∈(Finset.Icc 1 (2^20-2)).filter
        (fun j => Nat.gcd j (2^20-1)=1 ∧ diffUnif 20 j=4),
        tenGoodBit (d%1023)=true ∧ (d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14))
    (hneg : ∀ i<1299, diffUnif 20 (twentyRefExponent i)≠4) : a 20≤3 := by
  classical
  let S := (Finset.Icc 1 (2^20-2)).filter (fun j => Nat.gcd j (2^20-1)=1 ∧ diffUnif 20 j=4)
  have hsub : S.image (orbit 20) ⊆ twentySurvivingOrbits := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    exact twenty_pointwise_from_verified_classes hd (hproj d hd).1 (hproj d hd).2 hneg
  change (S.image (orbit 20)).card≤3
  exact (Finset.card_le_card hsub).trans_eq twenty_surviving_orbit_count

end MathFleet.W23.A401119
