module

public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace EndpointGapPopulation

open Finset

/-- Strictly increasing pairs from `S` whose difference is at most `K`. -/
def nearPairs (S : Finset Nat) (K : Nat) : Finset (Nat × Nat) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ K)

/-- Each member of a bin except its maximum begins a close pair.
The maxima map injectively to bins of width `K + 1`. -/
theorem near_count {S : Finset Nat} {H K : Nat} (cap : ∀ d ∈ S, d ≤ H) :
    S.card ≤ (nearPairs S K).card + (H / (K + 1) + 1) := by
  classical
  let bin (x : Nat) := x / (K + 1)
  let hasLarger (x : Nat) := ∃ y ∈ S, x < y ∧ bin y = bin x
  let next (x : Nat) := if h : hasLarger x then h.choose else x
  have close {x y : Nat} (h : bin y = bin x) : y - x ≤ K := by
    apply Nat.sub_le_iff_le_add'.mpr
    change y / (K + 1) = x / (K + 1) at h
    calc
      y = y / (K + 1) * (K + 1) + y % (K + 1) := (Nat.div_add_mod' _ _).symm
      _ = x / (K + 1) * (K + 1) + y % (K + 1) := by rw [h]
      _ ≤ x + K := Nat.add_le_add (Nat.div_mul_le_self _ _)
        (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.zero_lt_succ K)))
  have pairs : (S.filter hasLarger).card ≤ (nearPairs S K).card := by
    apply card_le_card_of_injOn (fun x => (x, next x))
    · intro x hx
      obtain ⟨hxS, h⟩ := mem_filter.mp hx
      have hn : next x ∈ S ∧ x < next x ∧ bin (next x) = bin x := by
        simpa only [next, dif_pos h] using h.choose_spec
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hxS, hn.1⟩, hn.2.1, close hn.2.2⟩
    · intro x _ y _ h
      exact congrArg Prod.fst h
  have bins : (S.filter (fun x => ¬ hasLarger x)).card ≤ (range (H / (K + 1) + 1)).card := by
    apply card_le_card_of_injOn bin
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (cap x (mem_filter.mp hx).1)))
    · intro x hx y hy h
      obtain ⟨hxS, hxMax⟩ := mem_filter.mp hx
      obtain ⟨hyS, hyMax⟩ := mem_filter.mp hy
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · exact (hxMax ⟨y, hyS, hxy, h.symm⟩).elim
      · exact hxy
      · exact (hyMax ⟨x, hxS, hxy, h⟩).elim
  rw [card_range] at bins
  calc
    S.card = (S.filter hasLarger).card + (S.filter (fun x => ¬ hasLarger x)).card :=
      (card_filter_add_card_filter_not (s := S) hasLarger).symm
    _ ≤ _ := Nat.add_le_add pairs bins

#print axioms near_count

end EndpointGapPopulation
