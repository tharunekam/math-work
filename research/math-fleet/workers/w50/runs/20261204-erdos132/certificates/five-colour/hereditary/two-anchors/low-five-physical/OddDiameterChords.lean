import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Notation.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Erdos132.OddDiameterChords

abbrev Point := ℝ × ℝ

def q (u : Point) : ℝ := u.1^2 + u.2^2
def dot (u v : Point) : ℝ := u.1*v.1 + u.2*v.2
def det (u v : Point) : ℝ := u.1*v.2-u.2*v.1
def sq (u v : Point) : ℝ := q (u-v)
def orient (o a b : Point) : ℝ := det (a-o) (b-o)

private theorem q_add (u v : Point) : q (u+v) = q u + q v + 2*dot u v := by
  simp only [q, dot, Prod.fst_add, Prod.snd_add]
  ring

/-- The bisector through an equidistant centre can be evaluated with two
determinants of genuine diameter edges. -/
theorem comparison_identity (u v w : Point) (balance : q u=q v) :
    q (u+v) * (sq w u - sq w v) =
      4*det u v*(det u w+det v w) := by
  simp only [q, sq, det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
  linear_combination
    ((u.1+v.1)^2+(u.2+v.2)^2-2*(w.1*(u.1+v.1)+w.2*(u.2+v.2)))*balance

theorem comparison (u v w : Point) (balance : q u=q v)
    (signs : 0 < det u v * (det u w+det v w)) : sq w v < sq w u := by
  have identity := comparison_identity u v w balance
  have aa : 0 ≤ q (u+v) := by unfold q; positivity
  by_contra! bad
  have prod := mul_nonpos_of_nonneg_of_nonpos aa (sub_nonpos.mpr bad)
  nlinarith

/-- With three consecutive maximal edges and a common two-step chord, the
last edge is the reflection of the first about the line of the middle edge. -/
theorem three_edges (u v w : Point) (R S : ℝ) (positive : 0<S)
    (hu : q u=R) (hv : q v=R) (hw : q w=R)
    (h2a : q (u+v)=S) (h2b : q (v+w)=S) (cap : q (u+v+w)≤R) :
    R*(u.1+w.1)=(S-2*R)*v.1 ∧ R*(u.2+w.2)=(S-2*R)*v.2 := by
  have neq : w≠u := by
    intro eq
    subst w
    have wrong : q (u+v+u) = R+2*S := by
      simp only [q, Prod.fst_add, Prod.snd_add] at hu hv h2a ⊢
      linear_combination 2*hu-hv+2*h2a
    linarith
  have ortho1 : v.1*(w.1-u.1)+v.2*(w.2-u.2)=0 := by
    simp only [q, Prod.fst_add, Prod.snd_add] at hu hw h2a h2b
    linear_combination (h2b-h2a-hw+hu)/2
  have ortho2 : (u.1+w.1)*(w.1-u.1)+(u.2+w.2)*(w.2-u.2)=0 := by
    simp only [q] at hu hw
    linear_combination hw-hu
  let z := v.1*(u.2+w.2)-v.2*(u.1+w.1)
  have zx : (w.1-u.1)*z=0 := by
    dsimp [z]
    linear_combination (u.2+w.2)*ortho1-v.2*ortho2
  have zy : (w.2-u.2)*z=0 := by
    dsimp [z]
    linear_combination v.1*ortho2-(u.1+w.1)*ortho1
  have iz : z=0 := by
    by_contra bad
    have ex := (mul_eq_zero.mp zx).resolve_right bad
    have ey := (mul_eq_zero.mp zy).resolve_right bad
    exact neq (Prod.ext (sub_eq_zero.mp ex) (sub_eq_zero.mp ey))
  have scalar : v.1*(u.1+w.1)+v.2*(u.2+w.2)=S-2*R := by
    simp only [q, Prod.fst_add, Prod.snd_add] at hu hv hw h2a h2b
    linear_combination (h2a+h2b-hu-2*hv-hw)/2
  dsimp [z] at iz
  simp only [q] at hv
  constructor
  · linear_combination v.1*scalar-v.2*iz-(u.1+w.1)*hv
  · linear_combination v.2*scalar+v.1*iz-(u.2+w.2)*hv

private theorem scale_square (p t : Point) (a b : ℝ)
    (x : a*p.1=b*t.1) (y : a*p.2=b*t.2) :
    a^2*q p=b^2*q t := by
  unfold q
  linear_combination (a*p.1+b*t.1)*x + (a*p.2+b*t.2)*y

/-- Squared chord values for three and four steps. The equations also work
without division; the diameter of distinct sites is positive. -/
theorem three_four (u v w x : Point) (R S : ℝ) (positive : 0<S)
    (hu : q u=R) (hv : q v=R) (hw : q w=R) (hx : q x=R)
    (uv : q (u+v)=S) (vw : q (v+w)=S) (wx : q (w+x)=S)
    (cap1 : q (u+v+w)≤R) (cap2 : q (v+w+x)≤R) :
    R^2*q (u+v+w)=(S-R)^2*R ∧ R^2*q (u+v+w+x)=(S-2*R)^2*S := by
  obtain ⟨a,b⟩ := three_edges u v w R S positive hu hv hw uv vw cap1
  obtain ⟨c,d⟩ := three_edges v w x R S positive hv hw hx vw wx cap2
  constructor
  · calc
      R^2*q (u+v+w) = (S-R)^2*q v := by
        apply scale_square
        · simp only [Prod.fst_add]
          linear_combination a
        · simp only [Prod.snd_add]
          linear_combination b
      _ = (S-R)^2*R := by rw [hv]
  · calc
      R^2*q (u+v+w+x) = (S-2*R)^2*q (v+w) := by
        apply scale_square
        · simp only [Prod.fst_add]
          linear_combination a+c
        · simp only [Prod.snd_add]
          linear_combination b+d
      _ = (S-2*R)^2*S := by rw [vw]

end Erdos132.OddDiameterChords
#print axioms Erdos132.OddDiameterChords.comparison_identity
#print axioms Erdos132.OddDiameterChords.comparison
#print axioms Erdos132.OddDiameterChords.three_edges
#print axioms Erdos132.OddDiameterChords.three_four
