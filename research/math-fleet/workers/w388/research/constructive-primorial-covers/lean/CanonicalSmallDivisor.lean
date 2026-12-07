import FormalConjectures.ErdosProblems.«687»
import CoverBlock

namespace W388CoverCertificate

/-- A verified small divisor at each translated site supplies the actual canonical covering. -/
theorem canonical_of_small_divisors (anchor cutoff width : ℕ)
    (checked : ∀ n, 1 ≤ n → n ≤ width → HasSmallDivisor anchor cutoff n) :
    width ≤ Erdos687.Y cutoff := by
  let multiple := (anchor + width + 1) * primorial cutoff
  let phase := multiple - anchor
  have large : anchor + width + 1 ≤ multiple := by
    have scale := Nat.mul_le_mul_left (anchor + width + 1)
      (show 1 ≤ primorial cutoff from primorial_pos cutoff)
    simpa [multiple] using scale
  have cover : Green46.IsCoveredByResidues cutoff width := by
    refine ⟨fun _ => phase, ?_⟩
    intro n hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨d, nontrivial, bound, hd⟩ := checked n lo hi
    obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have below : p ≤ cutoff := (Nat.le_of_dvd (by omega : 0 < d) pd).trans bound
    have pm : p ∣ multiple := Nat.dvd_mul_left_of_dvd (pp.dvd_primorial_iff.mpr below) _
    have site : p ∣ anchor+n := pd.trans hd
    refine ⟨p, below, pp, ?_⟩
    have in_range : n ≤ phase := by dsimp [phase]; omega
    apply (Nat.modEq_iff_dvd' in_range).mpr
    have sub : phase - n = multiple - (anchor+n) := by dsimp [phase]; omega
    rw [sub]
    exact Nat.dvd_sub pm site
  exact le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues cutoff n})
    ⟨primorial cutoff, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ cover

#print axioms canonical_of_small_divisors

end W388CoverCertificate
