import FivePinProjection

namespace Erdos132.FivePinProjection

theorem circle_line_parameter {a b c d t : ℝ}
    (first : a^2+b^2=1) (second : c^2+d^2=1)
    (distinct : (c-a)^2+(d-b)^2≠0)
    (onCircle : (a+t*(c-a))^2+(b+t*(d-b))^2=1) : t=0 ∨ t=1 := by
  have polynomial : t*(t-1)*((c-a)^2+(d-b)^2)=0 := by
    linear_combination onCircle - (1-t)*first - t*second
  have roots := (mul_eq_zero.mp polynomial).resolve_right distinct
  rcases mul_eq_zero.mp roots with zero | one
  · exact Or.inl zero
  · exact Or.inr (sub_eq_zero.mp one)

theorem no_third_equal_spoke {a b c d e f x y : ℝ}
    (first : a^2+b^2=1) (second : c^2+d^2=1) (third : e^2+f^2=1)
    (noncollinear : (c-a)*(f-b)-(d-b)*(e-a)≠0)
    (noncentral : x≠0 ∨ y≠0) :
    ¬ (spoke x y a b=spoke x y c d ∧ spoke x y a b=spoke x y e f) := by
  rintro ⟨same₁,same₂⟩
  have row₁ : (c-a)*x+(d-b)*y=0 := by
    linarith [difference first second x y]
  have row₂ : (e-a)*x+(f-b)*y=0 := by
    linarith [difference first third x y]
  have eq := unique_coordinates (x' := 0) (y' := 0) noncollinear
    (by simpa only [mul_zero,add_zero] using row₁) (by simpa only [mul_zero,add_zero] using row₂)
  exact noncentral.elim (fun h => h eq.1) (fun h => h eq.2)

theorem three_known_spokes {α : Type*} [DecidableEq α] (labels : Fin 5 → α)
    (known : Finset α) (fresh : α) (coverage : ∀ i, labels i ∈ known ∨ labels i=fresh)
    (fresh_count : (Finset.univ.filter fun i => labels i=fresh).card≤2) :
    3≤(Finset.univ.filter fun i => labels i∈known).card := by
  classical
  let oldSites := Finset.univ.filter fun i => labels i∈known
  let newSites := Finset.univ.filter fun i => labels i=fresh
  have covers : (Finset.univ : Finset (Fin 5)) ⊆ oldSites ∪ newSites := by
    intro i _
    rcases coverage i with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have lower : 5≤oldSites.card+newSites.card := by
    calc
      5 = (Finset.univ : Finset (Fin 5)).card := by decide
      _ ≤ (oldSites ∪ newSites).card := Finset.card_le_card covers
      _ ≤ oldSites.card+newSites.card := Finset.card_union_le _ _
  change 3≤oldSites.card
  change newSites.card≤2 at fresh_count
  omega

end Erdos132.FivePinProjection

#print axioms Erdos132.FivePinProjection.circle_line_parameter
#print axioms Erdos132.FivePinProjection.no_third_equal_spoke
#print axioms Erdos132.FivePinProjection.three_known_spokes
