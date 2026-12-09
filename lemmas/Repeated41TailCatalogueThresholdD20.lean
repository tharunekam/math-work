import Repeated41TailPrimeThresholdD20
import Support53791Catalogue

namespace Repeated41TailCatalogueThresholdD20

open Repeated41Tail1913Structure Repeated41TailPrimeThresholdD20
open Erdos1052.Support53791.Catalogue

set_option exponentiation.threshold 5400
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The verified 305-entry catalogue contains exactly one divisor of either binary component. -/
theorem only_five_in_catalogue {d p : ℕ} (which : d = 2657 ∨ d = 2659)
    (mem : p ∈ primes) (factor : p ∣ 4 ^ d + 1) : p = 5 := by
  have rows : primes.all (fun q => decide (q = 5 ∨ ¬q ∣ 4 ^ d + 1)) = true := by
    rcases which with rfl | rfl <;> decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp rows p mem)).resolve_right (fun h => h factor)

/-- With the finite successor law, an occurring root other than 5 exceeds the catalogue cutoff. -/
theorem occurring_root_bound {occurs : ℕ → Prop} (successors : SuccessorLaw occurs)
    {d p : ℕ} (which : d = 2657 ∨ d = 2659) (member : occurs p) (factor : p ∣ 4 ^ d + 1) :
    p = 5 ∨ 10 ^ 12 < p := by
  by_cases h : p ≤ 10 ^ 12
  · exact Or.inl (only_five_in_catalogue which (covers successors p member h) factor)
  · exact Or.inr (Nat.lt_of_not_ge h)

/-- Each individual residual index forces four ordinary primes above the finite catalogue
under the additional successor law for a support containing the ordinary primes. -/
theorem four_above_catalogue {ordinary occurs : ℕ → Prop} {u d : ℕ} (laws : Laws u ordinary)
    (successors : SuccessorLaw occurs) (incl : ∀ p, ordinary p → occurs p)
    (which : d = 2657 ∨ d = 2659) (hd : d ∣ u) :
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ ∀ p ∈ S, p.Prime ∧ ordinary p ∧ p ∣ 4 ^ d + 1 ∧
      12 * d ∣ p - 1 ∧ 10 ^ 12 < p := by
  have packet : ∃ S : Finset ℕ, 4 ≤ S.card ∧ ∀ p ∈ S,
      p.Prime ∧ ordinary p ∧ p ∣ 4 ^ d + 1 ∧ 12 * d ∣ p - 1 ∧ 12 * d * 100001 + 1 ≤ p := by
    rcases which with rfl | rfl
    · exact four_large_2657 laws hd
    · exact four_large_2659 laws hd
  obtain ⟨S, large, all⟩ := packet
  refine ⟨S, large, ?_⟩
  intro p hp
  obtain ⟨prime, ho, factor, step, lower⟩ := all p hp
  have gt : 5 < p := by rcases which with rfl | rfl <;> omega
  exact ⟨prime, ho, factor, step,
    (occurring_root_bound successors which (incl p ho) factor).resolve_left (Nat.ne_of_gt gt)⟩

/-- A global trillion cap on ordinary primes together with the finite successor law
excludes each residual index individually. -/
theorem neither_index_at_cap {ordinary occurs : ℕ → Prop} {u : ℕ} (laws : Laws u ordinary)
    (successors : SuccessorLaw occurs) (incl : ∀ p, ordinary p → occurs p)
    (cap : ∀ p, ordinary p → p ≤ 10 ^ 12) : (¬2657 ∣ u) ∧ (¬2659 ∣ u) := by
  have impossible (d : ℕ) (which : d = 2657 ∨ d = 2659) (hd : d ∣ u) : False := by
    obtain ⟨S, card, members⟩ := four_above_catalogue laws successors incl which hd
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨_, ho, _, _, lower⟩ := members p hp
    exact (Nat.not_lt_of_ge (cap p ho)) lower
  exact ⟨impossible 2657 (Or.inl rfl), impossible 2659 (Or.inr rfl)⟩

#print axioms only_five_in_catalogue
#print axioms occurring_root_bound
#print axioms four_above_catalogue
#print axioms neither_index_at_cap
end Repeated41TailCatalogueThresholdD20
