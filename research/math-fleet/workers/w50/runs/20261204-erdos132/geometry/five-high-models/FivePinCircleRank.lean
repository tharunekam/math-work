import FivePinCoverage

namespace Erdos132.FivePinProjection

private theorem collinear_unit_chord {a b c d e f : ℝ}
    (first : a^2+b^2=1) (second : c^2+d^2=1) (third : e^2+f^2=1)
    (den : c-a≠0) (line : (c-a)*(f-b)-(d-b)*(e-a)=0) :
    (a=e ∧ b=f) ∨ (c=e ∧ d=f) := by
  let t := (e-a)/(c-a)
  have tx : t*(c-a)=e-a := div_mul_cancel₀ _ den
  have z : (c-a)*(t*(d-b)-(f-b))=0 := by
    linear_combination (d-b)*tx - line
  have ty := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left den)
  have ex : a+t*(c-a)=e := by linarith
  have ey : b+t*(d-b)=f := by linarith
  have onCircle : (a+t*(c-a))^2+(b+t*(d-b))^2=1 := by rw [ex,ey,third]
  have pos : 0<(c-a)^2 := sq_pos_of_ne_zero den
  have distinct := ne_of_gt (add_pos_of_pos_of_nonneg pos (sq_nonneg (d-b)))
  rcases circle_line_parameter first second distinct onCircle with zero | one
  · left
    simpa only [zero,zero_mul,add_zero] using And.intro ex ey
  · right
    rw [one,one_mul] at ex ey
    constructor <;> linarith

theorem distinct_unit_triple_noncollinear {a b c d e f : ℝ}
    (first : a^2+b^2=1) (second : c^2+d^2=1) (third : e^2+f^2=1)
    (ab : a≠c ∨ b≠d) (ac : a≠e ∨ b≠f) (bc : c≠e ∨ d≠f) :
    (c-a)*(f-b)-(d-b)*(e-a)≠0 := by
  intro line
  have endpoints : (a=e ∧ b=f) ∨ (c=e ∧ d=f) := by
    rcases ab with hx | hy
    · exact collinear_unit_chord first second third (sub_ne_zero.mpr hx.symm) line
    · have swapped : (d-b)*(e-a)-(c-a)*(f-b)=0 := by linear_combination -line
      have firstSwap : b^2+a^2=1 := (add_comm _ _).trans first
      have secondSwap : d^2+c^2=1 := (add_comm _ _).trans second
      have thirdSwap : f^2+e^2=1 := (add_comm _ _).trans third
      rcases collinear_unit_chord firstSwap secondSwap thirdSwap
        (sub_ne_zero.mpr hy.symm) swapped with left | right
      · exact Or.inl ⟨left.2,left.1⟩
      · exact Or.inr ⟨right.2,right.1⟩
  rcases endpoints with left | right
  · exact ac.elim (fun h => h left.1) (fun h => h left.2)
  · exact bc.elim (fun h => h right.1) (fun h => h right.2)

theorem distinct_unit_triple_no_common_spoke {a b c d e f x y : ℝ}
    (first : a^2+b^2=1) (second : c^2+d^2=1) (third : e^2+f^2=1)
    (ab : a≠c ∨ b≠d) (ac : a≠e ∨ b≠f) (bc : c≠e ∨ d≠f)
    (noncentral : x≠0 ∨ y≠0) :
    ¬ (spoke x y a b=spoke x y c d ∧ spoke x y a b=spoke x y e f) :=
  no_third_equal_spoke first second third
    (distinct_unit_triple_noncollinear first second third ab ac bc) noncentral

end Erdos132.FivePinProjection

#print axioms Erdos132.FivePinProjection.distinct_unit_triple_noncollinear
#print axioms Erdos132.FivePinProjection.distinct_unit_triple_no_common_spoke
