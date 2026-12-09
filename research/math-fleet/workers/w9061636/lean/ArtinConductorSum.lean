import InertiaConductorDimension
import Mathlib.GroupTheory.Coset.Card

namespace BealCM

/-- Equality of all terms in the Artin-conductor formula before and after
reduction. The family can be the nontrivial lower ramification groups; the
statement also holds for any finite list of subgroups, including repeated ones. -/
theorem prime_to_p_artin_sum_preserved {p : ℕ} [Fact (Nat.Prime p)]
    {G n ι : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n] [Fintype ι]
    (hn : Fintype.card n<p) (hG : ¬p∣Fintype.card G)
    (H : ι → Subgroup G) [∀ i, Fintype (H i)] (ρ : G →* Matrix n n ℤ_[p]) :
    (∑ i : ι, ((Fintype.card (H i):ℚ) / Fintype.card G) *
      ((Fintype.card n : ℚ) - Module.finrank ℚ_[p]
        (coefficientRepresentation (algebraMap ℤ_[p] ℚ_[p]) (ρ.comp (H i).subtype)).invariants)) =
    ∑ i : ι, ((Fintype.card (H i):ℚ) / Fintype.card G) *
      ((Fintype.card n : ℚ) - Module.finrank (ZMod p)
        (coefficientRepresentation (PadicInt.toZMod (p := p)) (ρ.comp (H i).subtype)).invariants) := by
  apply Finset.sum_congr rfl
  intro i _
  have hcard : Fintype.card (H i) ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using (H i).card_subgroup_dvd_card
  rw [prime_to_p_inertia_fixed_dimensions hn (fun h => hG (h.trans hcard)) (ρ.comp (H i).subtype)]

/-- At 5, the splitting-group order divides twenty. -/
theorem registered_artin_sum_preserved {p : ℕ} [Fact (Nat.Prime p)]
    {G n ι : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n] [Fintype ι]
    (hp : 113≤p) (hn : Fintype.card n≤4) (hG : Fintype.card G∣20)
    (H : ι → Subgroup G) [∀ i, Fintype (H i)] (ρ : G →* Matrix n n ℤ_[p]) :
    (∑ i : ι, ((Fintype.card (H i):ℚ) / Fintype.card G) *
      ((Fintype.card n : ℚ) - Module.finrank ℚ_[p]
        (coefficientRepresentation (algebraMap ℤ_[p] ℚ_[p]) (ρ.comp (H i).subtype)).invariants)) =
    ∑ i : ι, ((Fintype.card (H i):ℚ) / Fintype.card G) *
      ((Fintype.card n : ℚ) - Module.finrank (ZMod p)
        (coefficientRepresentation (PadicInt.toZMod (p := p)) (ρ.comp (H i).subtype)).invariants) := by
  apply prime_to_p_artin_sum_preserved (by omega : Fintype.card n<p) _ H ρ
  intro h
  have := Nat.le_of_dvd (by decide : 0<20) (h.trans hG)
  omega

/-- At 3, both the cyclic tame group of order four and the dicyclic group of
order twelve are covered, conditional only on the corresponding integral action. -/
theorem registered_three_artin_sum_preserved {p : ℕ} [Fact (Nat.Prime p)]
    {G n ι : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n] [Fintype ι]
    (hp : 113≤p) (hn : Fintype.card n≤4) (hG : Fintype.card G∣12)
    (H : ι → Subgroup G) [∀ i, Fintype (H i)] (ρ : G →* Matrix n n ℤ_[p]) :
    (∑ i : ι, ((Fintype.card (H i):ℚ) / Fintype.card G) *
      ((Fintype.card n : ℚ) - Module.finrank ℚ_[p]
        (coefficientRepresentation (algebraMap ℤ_[p] ℚ_[p]) (ρ.comp (H i).subtype)).invariants)) =
    ∑ i : ι, ((Fintype.card (H i):ℚ) / Fintype.card G) *
      ((Fintype.card n : ℚ) - Module.finrank (ZMod p)
        (coefficientRepresentation (PadicInt.toZMod (p := p)) (ρ.comp (H i).subtype)).invariants) := by
  apply prime_to_p_artin_sum_preserved (by omega : Fintype.card n<p) _ H ρ
  intro h
  have := Nat.le_of_dvd (by decide : 0<12) (h.trans hG)
  omega

#print axioms prime_to_p_artin_sum_preserved
#print axioms registered_artin_sum_preserved
#print axioms registered_three_artin_sum_preserved
end BealCM
