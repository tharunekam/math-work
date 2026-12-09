import Repeated41PhysicalEscapeD20
import Repeated41TailTwoCatalogueRootsD20

/-! Two distinct ordinary physical primes beyond the catalogue cutoff. -/

namespace Repeated41PhysicalTwoPrimesD20
open Repeated41Tail1913Structure Repeated41PhysicalEscapeD20
open Erdos1052.Support53791.Catalogue

/-- Every large prime index dividing the half-exponent forces two distinct ordinary
physical prime divisors beyond the complete small-prime catalogue. -/
theorem two_at_index {u d : ℕ} {ordinary occurs : ℕ → Prop}
    (laws : Laws u ordinary) (law : SuccessorLaw occurs)
    (includeOrd : ∀ q, ordinary q → occurs q)
    (hd : d.Prime) (large : 2657 ≤ d) (divides : d ∣ u) :
    ∃ p q : ℕ, p ≠ q ∧ (p.Prime ∧ ordinary p ∧ occurs p ∧ 10^12 < p ∧ p ∣ 4^d+1) ∧
      (q.Prime ∧ ordinary q ∧ occurs q ∧ 10^12 < q ∧ q ∣ 4^d+1) := by
  obtain ⟨p, q, hne, hp, p5, pf, hq, q5, qf⟩ :=
    Repeated41TailTwoCatalogueRootsD20.exists_two_nonfive_roots hd large
  obtain ⟨op, ap, lp⟩ := large_root laws law includeOrd hd large divides hp p5 pf
  obtain ⟨oq, aq, lq⟩ := large_root laws law includeOrd hd large divides hq q5 qf
  exact ⟨p, q, hne, ⟨hp, op, ap, lp, pf⟩, ⟨hq, oq, aq, lq, qf⟩⟩

/-- Some prime divisor of the half-exponent forces this pair under the original scalar conditions. -/
theorem two_above_trillion {a : ℕ} {ordinary occurs : ℕ → Prop}
    (laws : Laws (a/2) ordinary) (law : SuccessorLaw occurs)
    (includeOrd : ∀ q, ordinary q → occurs q)
    (ha : a%4 = 2) (h20 : a%20 ≠ 10) (h28 : a%28 ≠ 14) (h64 : 64 ≤ a) (h3 : ¬ 3 ∣ a) :
    ∃ d : ℕ, d.Prime ∧ 2657 ≤ d ∧ d ∣ a/2 ∧ ∃ p q : ℕ, p ≠ q ∧
      (p.Prime ∧ ordinary p ∧ occurs p ∧ 10^12 < p ∧ p ∣ 4^d+1) ∧
      (q.Prime ∧ ordinary q ∧ occurs q ∧ 10^12 < q ∧ q ∣ 4^d+1) := by
  obtain ⟨d, hd, lo, dv⟩ := prime_index laws ha h20 h28 h64 h3
  exact ⟨d, hd, lo, dv, two_at_index laws law includeOrd hd lo dv⟩

#print axioms two_at_index
#print axioms two_above_trillion
end Repeated41PhysicalTwoPrimesD20
