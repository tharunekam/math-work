import Repeated41CatalogueRowsD20
import Repeated41TailCatalogueRootWitnessD20
import Repeated41TailTwoGapsD20
import Support53791Catalogue

/-! Prime suppliers outside a trillion in the repeated-41 branch of Erdős 1052. -/

namespace Repeated41PhysicalEscapeD20

open Repeated41Tail1913Structure Repeated41TailRows
open Erdos1052.Support53791.Catalogue

/-- Each non-5 root of an admissible large prime index is an ordinary physical prime above the cutoff. -/
theorem large_root {u d p : ℕ} {ordinary occurs : ℕ → Prop}
    (laws : Laws u ordinary) (law : SuccessorLaw occurs)
    (includeOrd : ∀ q, ordinary q → occurs q)
    (hd : d.Prime) (large : 2657 ≤ d) (divides : d ∣ u)
    (prime : p.Prime) (ne : p ≠ 5) (factor : p ∣ 4^d+1) :
    ordinary p ∧ occurs p ∧ 10^12 < p := by
  have out : ¬ (p ∈ primes ∨ p ∈ anchors) := by
    intro member
    rcases Repeated41CatalogueRowsD20.classify p d member hd large factor with eq | ⟨_, index⟩
    · exact ne eq
    · exact Repeated41TailCatalogueRootWitnessD20.exclude369541363 laws (index ▸ divides)
  have admitted : Admissible p :=
    ⟨⟨prime.two_le, fun _ h => (Nat.dvd_prime prime).mp h⟩, fun h => out (Or.inr h)⟩
  have ho := laws.seed p admitted (Repeated41TailOddMultiplier.lift factor divides laws.odd)
  have occ := includeOrd p ho
  refine ⟨ho, occ, ?_⟩
  by_contra! cap
  exact out (Or.inl (covers law p occ cap))

/-- The historical scalar conditions force a prime index to which the escape theorem applies. -/
theorem prime_index {a : ℕ} {ordinary : ℕ → Prop} (laws : Laws (a/2) ordinary)
    (ha : a%4 = 2) (h20 : a%20 ≠ 10) (h28 : a%28 ≠ 14) (h64 : 64 ≤ a)
    (h3 : ¬ 3 ∣ a) : ∃ d : ℕ, d.Prime ∧ 2657 ≤ d ∧ d ∣ a/2 := by
  let d := (a/2).minFac
  have prime : d.Prime := Nat.minFac_prime (by omega : a/2 ≠ 1)
  have hd : d ∣ a/2 := Nat.minFac_dvd _
  have h := Repeated41TailTwoGapsD20.divisor_cases laws ha h20 h28 h64 h3 hd prime.two_le
  exact ⟨d, prime, by omega, hd⟩

/-- The repeated-41 supplier laws and the physical successor law cannot both hold
with every ordinary prime at most one trillion under the existing scalar conditions. -/
theorem no_bounded_support {a : ℕ} {ordinary occurs : ℕ → Prop}
    (laws : Laws (a/2) ordinary) (law : SuccessorLaw occurs)
    (includeOrd : ∀ q, ordinary q → occurs q)
    (ha : a%4 = 2) (h20 : a%20 ≠ 10) (h28 : a%28 ≠ 14) (h64 : 64 ≤ a)
    (h3 : ¬ 3 ∣ a) (cap : ∀ q, ordinary q → q ≤ 10^12) : False := by
  obtain ⟨d, hd, lo, dv⟩ := prime_index laws ha h20 h28 h64 h3
  obtain ⟨p, hp, ne, factor⟩ := Repeated41TailCatalogueRootWitnessD20.exists_nonfive_root hd lo
  obtain ⟨ho, _, gt⟩ := large_root laws law includeOrd hd lo dv hp ne factor
  exact (not_lt_of_ge (cap p ho)) gt

#print axioms large_root
#print axioms prime_index
#print axioms no_bounded_support
end Repeated41PhysicalEscapeD20
