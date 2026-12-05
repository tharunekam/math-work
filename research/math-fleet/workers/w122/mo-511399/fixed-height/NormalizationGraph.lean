import Init.Data.Rat.Lemmas

namespace W122.NormalizationGraph

theorem centered {t b c L T : Rat} (ht : t*T=1) (h : 1+c*t=L*(1+b*t)) :
    c+T=L*(b+T) := by grind

theorem first_factor {x b T X : Rat} (hx : x*X=1) :
    1+b*x = x*((b+T)-(T-X)) := by grind

theorem second_factor {x b c L T X : Rat} (hx : x*X=1) (hc : c+T=L*(b+T)) :
    1+c*x = x*(L*(b+T)-(T-X)) := by grind

theorem ordered_neighbors {e f q : Rat} (he : 0<e) (hef : e<f) (hq : 1<q)
    (ha : f=q*e ∨ e=q*f) : f=q*e := by
  rcases ha with h | h
  · exact h
  · have hf : 0<f := by grind
    have hmul := Rat.mul_lt_mul_of_pos_right hq hf
    grind

theorem no_three_edges {e f g q : Rat} (he : 0<e) (hef : e<f) (hfg : f<g) (hq : 1<q)
    (h1 : f=q*e ∨ e=q*f) (h2 : g=q*f ∨ f=q*g) : ¬(g=q*e ∨ e=q*g) := by
  intro h3
  have hf : 0<f := by grind
  have heg : e<g := by grind
  have a := ordered_neighbors he hef hq h1
  have b := ordered_neighbors hf hfg hq h2
  have c := ordered_neighbors he heg hq h3
  grind

#print axioms centered
#print axioms first_factor
#print axioms second_factor
#print axioms ordered_neighbors
#print axioms no_three_edges
end W122.NormalizationGraph
