import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace Fleet687.ProfileStability
open Finset

/-- Sites that survive one forbidden residue per modulus. -/
def survivors (S P : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  S.filter fun n => ∀ p ∈ P, n % p ≠ a p % p

/-- When a row changes, only the sites it hits in the new profile can disappear.
The upper bound may sieve by any of the unchanged rows before charging a loss. -/
theorem change_count (S P F : Finset ℕ) (a b : ℕ → ℕ)
    (agree : ∀ p ∈ P, p ∉ F → a p % p = b p % p) :
    (survivors S P a).card ≤ (survivors S P b).card +
      ∑ p ∈ F, ((survivors S (P \ F) a).filter fun n => n % p = b p % p).card := by
  classical
  let A := survivors S P a
  let B := survivors S P b
  let R := fun p => (survivors S (P \ F) a).filter fun n => n % p = b p % p
  have sub : A \ B ⊆ F.biUnion R := by
    intro n hn
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hn
    have ha' := Finset.mem_filter.mp ha
    have hhit : ∃ p ∈ P, n % p = b p % p := by
      by_contra! h
      exact hb (Finset.mem_filter.mpr ⟨ha'.1, h⟩)
    obtain ⟨p, hp, hn⟩ := hhit
    have hf : p ∈ F := by
      by_contra h
      exact ha'.2 p hp (hn.trans (agree p hp h).symm)
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hf, Finset.mem_filter.mpr ⟨?_, hn⟩⟩
    exact Finset.mem_filter.mpr ⟨ha'.1, fun q hq => ha'.2 q (Finset.mem_sdiff.mp hq).1⟩
  have hd : (A \ B).card ≤ ∑ p ∈ F, (R p).card :=
    (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have hc : A.card ≤ (A \ B).card + B.card := Finset.card_le_card_sdiff_add_card
  change A.card ≤ B.card + ∑ p ∈ F, (R p).card
  omega

/-- A single empty profile controls every profile in its CRT fibre. Capacities
are evaluated on the common small-prime survivors at the initially selected rows. -/
theorem fibre_of_empty (S P F : Finset ℕ) (a b : ℕ → ℕ)
    (agree : ∀ p ∈ P, p ∉ F → b p % p = a p % p)
    (empty : survivors S P a = ∅) :
    (survivors S P b).card ≤
      ∑ p ∈ F, ((survivors S (P \ F) a).filter fun n => n % p = a p % p).card := by
  classical
  have same : survivors S (P \ F) b = survivors S (P \ F) a := by
    ext n
    simp only [survivors, Finset.mem_filter]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    rw [agree p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2]
  simpa only [empty, Finset.card_empty, zero_add, same] using change_count S P F b a agree

#print axioms change_count
#print axioms fibre_of_empty
end Fleet687.ProfileStability
