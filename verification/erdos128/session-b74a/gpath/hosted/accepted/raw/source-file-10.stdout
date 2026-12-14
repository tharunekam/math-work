import E128SessionB74a.GPath.Weighted
set_option autoImplicit false
noncomputable section
namespace E128B74aWeightedGuard

theorem weighted_choice_expanded {α : Type*} (l : List α)
    (weight : α → ℕ) (value : α → ℝ) (den : ℕ) (bound : ℝ)
    (hden : 0 < den) (hsum : (l.map weight).sum = den)
    (hweight : ∀ a ∈ l, 0 < weight a)
    (hbound : (l.map (fun a => (weight a : ℝ) * value a)).sum ≤
      (den : ℝ) * bound) :
    ∃ a ∈ l, value a ≤ bound :=
  E128SessionB74a.GPath.positive_weighted_choice l weight value den bound
    hden hsum hweight hbound

end E128B74aWeightedGuard

#check E128SessionB74a.GPath.positive_weighted_choice
#print axioms E128B74aWeightedGuard.weighted_choice_expanded
#print axioms E128SessionB74a.GPath.positive_weighted_choice
