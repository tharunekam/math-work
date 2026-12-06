import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
# Eight fixed signs in the sixteen-point Erdős 107 case

The registered target is the first branch of @paulogeyer's reflection reduction.
A certificate takes as input a hypothetical coloring with both joined chains absent.
The following step restores the original existential conclusion from this contradiction.
-/

namespace Erdos107EightAnchors

set_option autoImplicit false

theorem of_no_counterexample {A B : Prop} (refute : ¬ A → ¬ B → False) : A ∨ B := by
  classical
  by_contra h
  exact refute (fun ha => h (Or.inl ha)) (fun hb => h (Or.inr hb))

abbrev Target : Prop := OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1

end Erdos107EightAnchors
