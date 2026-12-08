import PlanarGram
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Erdos132.SevenLatticeRadii
open Erdos132.PlanarGram (Plane sqDist gramPolynomial gram_eq_zero)

def palette : List ℤ := [1,3,4,7,9,12,13]

def heron (a b c : ℤ) : ℤ := 2*(a*b+b*c+c*a)-a^2-b^2-c^2

theorem finite_check :
    [9,12].all (fun r=>palette.all (fun a=>palette.all (fun b=>palette.all
      (fun c=>decide (r*heron a b c ≠ a*b*c)))))=true := by decide

/-- Any Euclidean point sees at most two sites of a seven-distance lattice
palette at either submaximal squared radius 9 or 12, up to scale. Its own
position need not lie on the old lattice or in the finite set. -/
theorem three_impossible {o x y z : Plane} {scale : ℝ} (positive : 0<scale)
    {r a b c : ℤ} (choice : r∈([9,12] : List ℤ))
    (ha : a∈palette) (hb : b∈palette) (hc : c∈palette)
    (ox : sqDist o x=scale*r) (oy : sqDist o y=scale*r) (oz : sqDist o z=scale*r)
    (xy : sqDist x y=scale*a) (xz : sqDist x z=scale*b) (yz : sqDist y z=scale*c) : False := by
  have er:=List.all_eq_true.mp finite_check r choice
  have ea:=List.all_eq_true.mp er a ha
  have eb:=List.all_eq_true.mp ea b hb
  have neq:=of_decide_eq_true (List.all_eq_true.mp eb c hc)
  apply neq
  have g:=gram_eq_zero o x y z
  rw [ox,oy,oz,xy,xz,yz] at g
  unfold gramPolynomial at g
  have factor : 2*scale^3*((r : ℝ)*(2*((a : ℝ)*b+(b : ℝ)*c+(c : ℝ)*a)-a^2-b^2-c^2)-
      (a : ℝ)*b*c)=0 := by nlinarith only [g]
  have nz : (2*scale^3:ℝ)≠0 := ne_of_gt (by positivity)
  have realEq:=sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left nz)
  unfold heron
  exact_mod_cast realEq

end Erdos132.SevenLatticeRadii
#print axioms Erdos132.SevenLatticeRadii.finite_check
#print axioms Erdos132.SevenLatticeRadii.three_impossible
