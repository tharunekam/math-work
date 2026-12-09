import Repeated41TailCatalogueThresholdD20
import Repeated41TailTrillionPrimesD20
import Repeated41TailTwoGapsD20

namespace Repeated41TailPhysicalExponentD20

open Repeated41Tail1913Structure Repeated41TailRows Repeated41TailCatalogueThresholdD20
open Repeated41TailMixedCofactorsD20 Repeated41TailMixedRootOrderD20
open Repeated41TailTwoPrimitivePrimesD20 Repeated41TailTrillionPrimesD20
open Erdos1052.Support53791.Catalogue

/-- The standard repeated-41 hypotheses and the finite-support cap exclude all divisors
of the half-exponent strictly between 1 and 3001. -/
theorem nontrivial_divisor_lower {ordinary occurs : ℕ → Prop} {a d : ℕ}
    (laws : Laws (a / 2) ordinary) (successors : SuccessorLaw occurs)
    (incl : ∀ p, ordinary p → occurs p) (cap : ∀ p, ordinary p → p ≤ 10 ^ 12)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a) (hd : d ∣ a / 2) (nontriv : 2 ≤ d) : 3001 ≤ d := by
  obtain ⟨no57, no59⟩ := neither_index_at_cap laws successors incl cap
  rcases Repeated41TailTwoGapsD20.divisor_cases laws ha h20 h28 h64 h3 hd nontriv with
      rfl | rfl | lower
  · exact False.elim (no57 hd)
  · exact False.elim (no59 hd)
  · exact lower

/-- With a physically supported ordinary set capped at one trillion, the full exponent is at least 6002. -/
theorem exponent_at_least_6002 {ordinary occurs : ℕ → Prop} {a : ℕ}
    (laws : Laws (a / 2) ordinary) (successors : SuccessorLaw occurs)
    (incl : ∀ p, ordinary p → occurs p) (cap : ∀ p, ordinary p → p ≤ 10 ^ 12)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a) : 6002 ≤ a := by
  have := nontrivial_divisor_lower laws successors incl cap ha h20 h28 h64 h3
    (Nat.dvd_refl (a / 2)) (by omega)
  omega

/-- An ordinary prime above 15 in the mixed binary component exceeds the physical
catalogue cutoff, whether it is inherited or primitive. -/
theorem mixed_occurring_root_bound {ordinary occurs : ℕ → Prop} {u p : ℕ}
    (laws : Laws u ordinary) (successors : SuccessorLaw occurs) (incl : ∀ r, ordinary r → occurs r)
    (prime : p.Prime) (ho : ordinary p) (large : 15 < p) (factor : p ∣ 4 ^ index + 1) :
    10 ^ 12 < p := by
  have inherited {d : ℕ} (which : d = 2657 ∨ d = 2659) (divides : p ∣ 4 ^ d + 1) : 10 ^ 12 < p :=
    (occurring_root_bound successors which (incl p ho) divides).resolve_left (by omega)
  by_cases left : p ∣ 4 ^ 2657 + 1
  · exact inherited (Or.inl rfl) left
  by_cases right : p ∣ 4 ^ 2659 + 1
  · exact inherited (Or.inr rfl) right
  have step := ((mixed_root_or_progression prime large factor).resolve_left left).resolve_left right
  have old := primitive_lower_bound prime large factor left right
  have primitive : PrimitivePrime p p := ⟨prime, dvd_refl _, factor, left, right, step, old⟩
  exact lt_of_lt_of_le (by decide) (primitive_trillion_bound laws ho primitive)

/-- If both indices divide the odd half-exponent, at least ten distinct ordinary prime
divisors of the mixed component exceed one trillion under the physical successor law. -/
theorem ten_above_catalogue {ordinary occurs : ℕ → Prop} {u : ℕ} (laws : Laws u ordinary)
    (successors : SuccessorLaw occurs) (incl : ∀ p, ordinary p → occurs p)
    (h57 : 2657 ∣ u) (h59 : 2659 ∣ u) :
    ∃ S : Finset ℕ, 10 ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ p ∉ anchors ∧ ordinary p ∧ p ∣ 4 ^ index + 1 ∧ 10 ^ 12 < p := by
  obtain ⟨S, card, members⟩ := ten_large laws h57 h59
  refine ⟨S, card, ?_⟩
  intro p hp
  obtain ⟨prime, outside, ho, factor, lower⟩ := members p hp
  exact ⟨prime, outside, ho, factor, mixed_occurring_root_bound laws successors incl prime ho (by omega) factor⟩

#print axioms nontrivial_divisor_lower
#print axioms exponent_at_least_6002
#print axioms mixed_occurring_root_bound
#print axioms ten_above_catalogue
end Repeated41TailPhysicalExponentD20
