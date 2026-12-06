import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1

namespace Erickson.BoundaryConsequence
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

/-- Read the registered boundary result in the original graph language. -/
theorem exact_avoidance (boundary : H1) {c m : Nat}
    (hc : 10<c) (lower : c≤2*m) (upper : 2*m≤c+2) : ¬P c m := by
  intro forced
  exact boundary c m hc (by omega) (by omega) lower upper (required forced) forced

/-- An even total above ten has two boundary palette sizes. -/
theorem even_forms (boundary : H1) {a : Nat} (ha : 5<a) :
    ¬P (2*a) a ∧ ¬P (2*a) (a+1) := by
  exact ⟨exact_avoidance boundary (by omega) (by omega) (by omega),
    exact_avoidance boundary (by omega) (by omega) (by omega)⟩

/-- An odd total above ten has one boundary size, including c=11 and m=6. -/
theorem odd_form (boundary : H1) {a : Nat} (ha : 5≤a) :
    ¬P (2*a+1) (a+1) :=
  exact_avoidance boundary (by omega) (by omega) (by omega)

#print axioms exact_avoidance
end Erickson.BoundaryConsequence
