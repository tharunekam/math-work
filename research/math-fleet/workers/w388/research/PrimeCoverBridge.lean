import FormalConjectures.ErdosProblems.«687»
import ElementaryCover

/-!
# A symmetric covered interval for the primorial sieve

Two distinct primes in `(y, x]` extend the centered covering to the first `2*y+1`
positive integers. This file expresses that construction using the canonical `Erdos687.Y`.
-/

namespace WheelCover

/-- Convert the explicit covering centered at y+1 to the canonical lower bound. -/
theorem canonical_symmetric_bound (y x q r : ℕ) (hy : 2 ≤ y) (yq : y < q) (yr : y < r)
    (qx : q ≤ x) (rx : r ≤ x) (hq : q.Prime) (hr : r.Prime) (qr : q ≠ r) :
    2*y+1 ≤ Erdos687.Y x := by
  obtain ⟨a, ha⟩ := symmetric_cover y x q r hy yq yr qx rx
    (Nat.prime_def_lt'.mp hq) (Nat.prime_def_lt'.mp hr) qr
  have hcover : Green46.IsCoveredByResidues x (2*y+1) := by
    refine ⟨a, fun m hm => ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    obtain ⟨p, px, hp, hc⟩ := ha m lo hi
    refine ⟨p, px, Nat.prime_def_lt'.mpr hp, ?_⟩
    rcases hc with ⟨h, d⟩ | ⟨h, d⟩
    · exact (Nat.modEq_iff_dvd' h).mpr d
    · exact ((Nat.modEq_iff_dvd' h).mpr d).symm
  change 2*y+1 ≤ sSup {n : ℕ | Green46.IsCoveredByResidues x n}
  apply le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues x n})
  · exact ⟨primorial x, fun _ hn => (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩
  · exact hcover

end WheelCover

#print axioms WheelCover.canonical_symmetric_bound
