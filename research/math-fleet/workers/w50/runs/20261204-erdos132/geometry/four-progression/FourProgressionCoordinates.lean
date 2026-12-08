import Mathlib

namespace Erdos132.FourProgression

def spoke (x y t : ℝ) : ℝ := (x-t)^2+y^2

theorem second_difference (x y t : ℝ) :
    spoke x y (t+2)-2*spoke x y (t+1)+spoke x y t=2 := by
  unfold spoke
  ring

theorem recover_abscissa (x y i j : ℝ) :
    2*(j-i)*x=spoke x y i-spoke x y j+j^2-i^2 := by
  unfold spoke
  ring

theorem equal_spokes {x y i j : ℝ} (distinct : i ≠ j)
    (same : spoke x y i = spoke x y j) : 2*x=i+j := by
  have h : (j-i)*(2*x-(i+j))=0 := by
    calc
      _ = spoke x y i - spoke x y j := by unfold spoke; ring
      _ = 0 := sub_eq_zero.mpr same
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr distinct.symm))

theorem height (x y D : ℝ) :
    4*D*(D*spoke x y 0)-(2*D*x)^2=(2*D*y)^2 := by
  unfold spoke
  ring

theorem pair_constraint (x y z w D : ℝ) :
    let X := 2*D*x
    let Z := 2*D*z
    let H := 4*D*(D*spoke x y 0)-X^2
    let J := 4*D*(D*spoke z w 0)-Z^2
    let M := 4*D*(D*spoke x y 0+D*spoke z w 0)-2*X*Z
    (M-4*D^2*((x-z)^2+(y-w)^2))^2=4*H*J := by
  dsimp only [spoke]
  ring

end Erdos132.FourProgression

#print axioms Erdos132.FourProgression.second_difference
#print axioms Erdos132.FourProgression.recover_abscissa
#print axioms Erdos132.FourProgression.equal_spokes
#print axioms Erdos132.FourProgression.height
#print axioms Erdos132.FourProgression.pair_constraint
