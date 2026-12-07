import FormalConjectures.ErdosProblems.«687»
import CanonicalGapPersistence
import NormalizeGap
import EndpointPair
import BitNumerical10070

namespace W388BitNumerical10070
open W388CoverCertificate W388GapPersistence

/-- Avoiding every nontrivial small divisor makes a site coprime to the actual
    primorial. A single such divisor certifies nonsurvival of an interior site. -/
theorem coprime_primorial_iff {x n : Nat} :
    (primorial x).Coprime n ↔ ∀ d, 2 ≤ d → d ≤ x → ¬d ∣ n := by
  constructor
  · intro h d nontrivial below hd
    obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have bound : p ≤ x := (Nat.le_of_dvd (by omega : 0 < d) pd).trans below
    have gp := Nat.dvd_gcd (pp.dvd_primorial_iff.mpr bound) (pd.trans hd)
    rw [h.gcd_eq_one] at gp
    have := Nat.le_of_dvd (by decide : 0 < 1) gp
    have := pp.two_le
    omega
  · intro avoid
    by_contra nonunit
    let g := (primorial x).gcd n
    have ne : g ≠ 1 := nonunit
    let p := g.minFac
    have pp : p.Prime := Nat.minFac_prime ne
    have pg : p ∣ g := Nat.minFac_dvd g
    exact avoid p pp.two_le (pp.dvd_primorial_iff.mp (pg.trans (Nat.gcd_dvd_left _ _)))
      (pg.trans (Nat.gcd_dvd_right _ _))

/-- The explicit large interval is an ordinary consecutive listed gap at
    the 105533 primorial cutoff. Both endpoint statements use the
    finite divisor sieve over all integers between 2 and 105533. -/
theorem exact_ordinary_gap : 760696 ∈ Erdos854.gapSet (primorial 105533) := by
  have positive : 0 < primorial 105533 := primorial_pos _
  have two : 2 ∣ primorial 105533 := Nat.prime_two.dvd_primorial_iff.mpr (by decide)
  have modulus := Nat.le_of_dvd positive two
  have h := normalize_long_gap (anchor:=anchor) (width:=760696) modulus (by decide)
    (coprime_primorial_iff.mpr endpointLeft) (coprime_primorial_iff.mpr endpointRight)
    (fun i lower upper cop => by
      obtain ⟨d,nontrivial,below,divides⟩ := small_divisors i lower (by omega)
      exact (coprime_primorial_iff.mp cop d nontrivial below) divides)
  exact canonical_gap_iff.mpr ⟨_,_,h,by omega⟩

#print axioms coprime_primorial_iff
#print axioms exact_ordinary_gap

end W388BitNumerical10070
