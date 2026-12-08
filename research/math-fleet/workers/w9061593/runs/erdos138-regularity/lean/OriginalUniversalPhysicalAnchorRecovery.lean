import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace E138Regularity.Higher.FreimanRank
open Finset

/-- The exact integer ledger for deterministic max-rank-gain sampling on
many simultaneous genuine rows. Uncovered mass decreases after every step;
the sum of added row ranks is bounded independently of the number of draws. -/
theorem deterministic_last_uncovered_bound (p J R contexts : ℕ)
    (uncovered gain : ℕ→ℕ) (decreasing : Antitone uncovered)
    (step : ∀ i≤J, uncovered i≤p*gain i)
    (total : (∑ i∈range (J+1), gain i)≤R*contexts) :
    (J+1)*uncovered J≤p*(R*contexts) := by
  calc
    (J+1)*uncovered J = ∑ _i∈range (J+1), uncovered J := by simp
    _ ≤ ∑ i∈range (J+1), p*gain i := by
      apply sum_le_sum
      intro i hi
      have before : i≤J := by have := mem_range.mp hi; omega
      exact (decreasing before).trans (step i before)
    _ = p*(∑ i∈range (J+1), gain i) := (mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left p total

/-- One selection of coefficients reconstructs every field/vector output
in the specified family. Coefficients depend on the site and grid only. -/
def UniversallyRecovered {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (family : Set (I→V)) (targets sources : Finset I) : Prop :=
  ∀ x∈targets, ∃ c : I→K, ∀ f∈family, f x=∑ y∈sources, c y • f y

/-- Compose two genuine reconstruction stages without making any new
choice depending on the output function. All leaves stay in the final
source list. This is the deterministic full-grid row-witness substitution. -/
theorem universallyRecovered_trans {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (family : Set (I→V)) (targets middle leaves : Finset I)
    (one : UniversallyRecovered (K:=K) family targets middle)
    (two : UniversallyRecovered (K:=K) family middle leaves) :
    UniversallyRecovered (K:=K) family targets leaves := by
  classical
  have each (y : I) : ∃ d : I→K, ∀ f∈family, y∈middle → f y=∑ z∈leaves, d z • f z := by
    by_cases hy : y∈middle
    · obtain ⟨d,works⟩ := two y hy
      exact ⟨d,fun f hf _ => works f hf⟩
    · exact ⟨0,fun _ _ hm => (hy hm).elim⟩
  choose d valid using each
  intro t ht
  obtain ⟨c,hc⟩ := one t ht
  refine ⟨fun z => ∑ y∈middle, c y*d y z,?_⟩
  intro f hf
  calc
    f t = ∑ y∈middle, c y • f y := hc f hf
    _ = ∑ y∈middle, ∑ z∈leaves, (c y*d y z) • f z := by
      apply sum_congr rfl
      intro y hy
      rw [valid y f hf hy,smul_sum]
      simp only [mul_smul]
    _ = ∑ z∈leaves, ∑ y∈middle, (c y*d y z) • f z := sum_comm
    _ = ∑ z∈leaves, (∑ y∈middle, c y*d y z) • f z := by
      simp only [sum_smul]

end E138Regularity.Higher.FreimanRank
