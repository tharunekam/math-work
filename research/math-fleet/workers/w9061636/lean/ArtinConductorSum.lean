import InertiaConductorDimension
import Mathlib.GroupTheory.Coset.Card

namespace BealCM

/-- Equality of all terms in the Artin-conductor formula before and after
reduction. The family can be the nontrivial lower ramification groups; the
statement also holds for any finite list of subgroups, including repeated ones. -/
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
  apply Finset.sum_congr rfl
  intro i _
  have hcard : Fintype.card (H i) ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using (H i).card_subgroup_dvd_card
  rw [registered_inertia_fixed_dimensions hp hn (hcard.trans hG) (ρ.comp (H i).subtype)]

#print axioms registered_artin_sum_preserved
end BealCM
