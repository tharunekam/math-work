module

public import Mathlib.NumberTheory.Primorial

namespace W388BitNumerical10070

/-- Avoiding every nontrivial small divisor makes a site coprime to the actual
    primorial. A single such divisor certifies nonsurvival of an interior site. -/
public theorem coprime_primorial_iff {x n : Nat} :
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


#print axioms coprime_primorial_iff

end W388BitNumerical10070
