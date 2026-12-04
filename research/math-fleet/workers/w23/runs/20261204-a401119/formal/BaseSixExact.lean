import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.BinaryResidues63
import FleetResearch.W23.A401119.Gold
import Mathlib

/-! The exact six-degree projection. Only the Gold exponent 5, its inverse
class, and the ordinary inverse are admissible over GF(64). -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119
open Classical

def degreeSixSeedOrbits : Finset (Finset ℕ) := {orbit 6 5, orbit 6 13, orbit 6 62}

set_option maxHeartbeats 500000 in
theorem degree_six_residue_cases : ∀ r : Fin 63, Nat.Coprime r.val 63 →
    r.val ∉ binary63ForbiddenResidues →
    ∃ k : Fin 6, r.val = (2 ^ k.val * 5) % 63 ∨
      r.val = (2 ^ k.val * 13) % 63 ∨ r.val = (2 ^ k.val * 62) % 63 := by
  decide +kernel

set_option maxHeartbeats 500000 in
theorem degree_six_good_orbit_table : ∀ r : Fin 63, Nat.Coprime r.val 63 →
    r.val ∉ binary63ForbiddenResidues → orbit 6 r.val ∈ degreeSixSeedOrbits := by
  decide +kernel

theorem degree_six_seed_card : degreeSixSeedOrbits.card = 3 := by decide +kernel

theorem degree_six_seed_uniformities :
    diffUnif 6 5 = 4 ∧ diffUnif 6 13 = 4 ∧ diffUnif 6 62 = 4 := by
  have h5 : diffUnif 6 5 = 4 :=
    diffUnif_gold_of_gcd_two (n := 6) (k := 2) (by decide) (by decide)
  have h38 := diffUnif_eq_of_mod_inverse 6 5 38 (by decide) (by decide)
    (by decide) (by decide)
  have h13 := diffUnif_shift_mod 6 38 1 (by decide) (by decide) (by decide)
  exact ⟨h5, h13.trans (h38.symm.trans h5), diffUnif_inverse (n := 6) (by decide) (by decide)⟩

theorem degree_six_diffUnif_classified {d : ℕ} (hd : d < 63) (hc : Nat.Coprime d 63) :
    diffUnif 6 d = 4 ↔ d ∉ binary63ForbiddenResidues := by
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    exact (by decide : ¬ Nat.Coprime 0 63) hc
  constructor
  · intro hg hb
    have hw := diffUnif_gt_four_of_mod63_residue (n := 6) (r := 1) (d := d)
      (by decide) (by decide) (by decide) (by simpa only [Nat.mod_eq_of_lt hd] using hb)
    omega
  · intro hg
    let r : Fin 63 := ⟨d, hd⟩
    obtain ⟨k, hk⟩ := degree_six_residue_cases r hc hg
    have transfer (s : ℕ) (hs : s ≠ 0) (hf : diffUnif 6 s = 4)
        (hr : d = (2 ^ k.val * s) % 63) : diffUnif 6 d = 4 := by
      have hne : (2 ^ k.val * s) % (2 ^ 6 - 1) ≠ 0 := hr ▸ hd0
      exact (congrArg (diffUnif 6) hr).trans
        ((diffUnif_shift_mod 6 s k.val (by decide) hs hne).trans hf)
    exact hk.elim (transfer 5 (by decide) degree_six_seed_uniformities.1)
      (fun h => h.elim (transfer 13 (by decide) degree_six_seed_uniformities.2.1)
        (transfer 62 (by decide) degree_six_seed_uniformities.2.2))

theorem degree_six_orbit_count : a 6 = 3 := by
  classical
  let S := ((Finset.Icc 1 (2 ^ 6 - 2)).filter
    (fun d => Nat.gcd d (2 ^ 6 - 1) = 1 ∧ diffUnif 6 d = 4)).image (orbit 6)
  have hS : S = degreeSixSeedOrbits := by
    apply Finset.Subset.antisymm
    · intro O hO
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hO
      obtain ⟨hr, hc, hf⟩ := Finset.mem_filter.mp hd
      have hlt : d < 63 := by
        have hu : d ≤ 62 := (Finset.mem_Icc.mp hr).2
        omega
      exact degree_six_good_orbit_table ⟨d, hlt⟩ hc ((degree_six_diffUnif_classified hlt hc).mp hf)
    · intro O hO
      have put (d : ℕ) (hr : d ∈ Finset.Icc 1 (2 ^ 6 - 2))
          (hc : Nat.gcd d (2 ^ 6 - 1) = 1) (hf : diffUnif 6 d = 4) : orbit 6 d ∈ S :=
        Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hr, hc, hf⟩, rfl⟩
      simp only [degreeSixSeedOrbits, Finset.mem_insert, Finset.mem_singleton] at hO
      rcases hO with h | h | h
      · rw [h]; exact put 5 (by decide) (by decide) degree_six_seed_uniformities.1
      · rw [h]; exact put 13 (by decide) (by decide) degree_six_seed_uniformities.2.1
      · rw [h]; exact put 62 (by decide) (by decide) degree_six_seed_uniformities.2.2
  change S.card = 3
  rw [hS, degree_six_seed_card]

theorem diffUnif_gt_four_of_six_divisor {n d : ℕ} (hn : n ≠ 0) (h6 : 6 ∣ n)
    (hr : d % 63 ≠ 0) (hb : d % 63 ∈ binary63ForbiddenResidues) :
    4 < diffUnif n d := by
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    exact hr rfl
  have hw := diffUnif_gt_four_of_mod63_residue (n := 6) (r := 1) (d := d % 63)
    (by decide) (by decide) (by decide) (by simpa only [Nat.mod_mod] using hb)
  exact hw.trans_le (diffUnif_subfield_mod_le (t := 6) (by decide) hn h6 d hd0 hr)

end MathFleet.W23.A401119
