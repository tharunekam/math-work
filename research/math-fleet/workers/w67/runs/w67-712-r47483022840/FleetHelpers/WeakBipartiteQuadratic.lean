import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FleetHelpers.WeakBipartiteQuadratic

def weight (v x y z d : ℝ) := 3*v+x+y+z+2*d
def one (v x y z d : ℝ) :=
  5*(2*v^2+2*v*(x+y+z+d)+x^2+y^2+z^2+d^2+2*d*(y+z)) -
    (weight v x y z d)^2

theorem singles (v x y z : ℝ) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0≤one v x y z 0 := by
  unfold one weight
  nlinarith only [sq_nonneg v,sq_nonneg x,sq_nonneg y,sq_nonneg z,
    sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z),
    mul_nonneg hv hx,mul_nonneg hv hy,mul_nonneg hv hz]

theorem disjoint (v x d : ℝ) : 0≤one v x 0 0 d := by
  have eq : one v x 0 0 d=(v+2*x-d)^2 := by unfold one weight; ring
  rw [eq]
  exact sq_nonneg _

private theorem lift (m d F A B : ℝ) (mn : 0≤m) (dn : 0≤d)
    (ha : 0≤A) (hb : 0≤B) (pos : 0<m+d)
    (eq : (m+d)*F=m*A+d*B+(m+d)*(m*d)) : 0≤F := by
  have h : 0≤(m+d)*F := by rw [eq]; positivity
  by_contra! neg
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg pos neg)

theorem one_conflict (v x z d : ℝ) (hv : 0≤v) (hx : 0≤x) (hz : 0≤z) (hd : 0≤d) :
    0≤one v x 0 z d := by
  by_cases zero : z+d=0
  · have eq : z=0 := by linarith only [zero,hz,hd]
    rw [eq]
    exact disjoint v x d
  apply lift z d _ (one v x 0 (z+d) 0) (one v x 0 0 (z+d)) hz hd
    (singles _ _ _ _ hv hx le_rfl (add_nonneg hz hd)) (disjoint _ _ _)
    (lt_of_le_of_ne (add_nonneg hz hd) (Ne.symm zero))
  unfold one weight
  ring

theorem only_one_double (v x y z d : ℝ) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y)
    (hz : 0≤z) (hd : 0≤d) : 0≤one v x y z d := by
  by_cases zero : y+d=0
  · have eq : y=0 := by linarith only [zero,hy,hd]
    rw [eq]
    exact one_conflict _ _ _ _ hv hx hz hd
  apply lift y d _ (one v x (y+d) z 0) (one v x 0 z (y+d)) hy hd
    (singles _ _ _ _ hv hx (add_nonneg hy hd) hz)
    (one_conflict _ _ _ _ hv hx hz (add_nonneg hy hd))
    (lt_of_le_of_ne (add_nonneg hy hd) (Ne.symm zero))
  unfold one weight
  ring

def cost (v x y z p q r : ℝ) :=
  2*v^2+2*v*(x+y+z+p+q+r)+x^2+y^2+z^2+(p+q+r)^2+
    2*((y+z)*p+(x+z)*q+(x+y)*r)

/-- p, q, r are the three proper double-edge masks, with complementary
singletons x, y, z. The weight of the complete mask is v. -/
theorem copositive (v x y z p q r : ℝ) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y)
    (hz : 0≤z) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) :
    (weight v x y z (p+q+r))^2≤5*cost v x y z p q r := by
  let D := p+q+r
  have dn : 0≤D := add_nonneg (add_nonneg hp hq) hr
  have X := only_one_double v x y z D hv hx hy hz dn
  have Y := only_one_double v y x z D hv hy hx hz dn
  have Z := only_one_double v z x y D hv hz hx hy dn
  by_cases zero : D=0
  · have pp : p=0 := by dsimp [D] at zero; linarith only [zero,hp,hq,hr]
    have qq : q=0 := by dsimp [D] at zero; linarith only [zero,hp,hq,hr]
    have rr : r=0 := by dsimp [D] at zero; linarith only [zero,hp,hq,hr]
    subst p; subst q; subst r
    dsimp [D,one,weight] at X
    unfold weight cost
    linarith only [X]
  have pos : 0<D := lt_of_le_of_ne dn (Ne.symm zero)
  have eq : D*(5*cost v x y z p q r-(weight v x y z D)^2)=
      p*one v x y z D+q*one v y x z D+r*one v z x y D := by
    dsimp [D,cost,one,weight]
    ring
  have ge : 0≤D*(5*cost v x y z p q r-(weight v x y z D)^2) := by
    rw [eq]
    exact add_nonneg (add_nonneg (mul_nonneg hp X) (mul_nonneg hq Y)) (mul_nonneg hr Z)
  by_contra! neg
  have bad := mul_neg_of_pos_of_neg pos (sub_neg.mpr neg)
  exact (not_lt_of_ge ge) bad

theorem envelope (a b W Q : ℝ) (good : W^2≤5*Q) :
    4*a*(b*W-a*Q)≤5*b^2 := by
  have h := mul_le_mul_of_nonneg_left good (sq_nonneg a)
  nlinarith only [h,sq_nonneg (2*a*W-5*b)]

theorem mass (a b : ℝ) (ba : b≤a) (unit : a+b=1) : 3*a^2*b+5*b^3/4≤17/32 := by
  have eq : a=1-b := by linarith only [unit]
  have small : 0≤1/2-b := by linarith only [ba,unit]
  have positive : 0≤68*b^2-62*b+17 := by nlinarith only [sq_nonneg (68*b-31)]
  rw [eq]
  nlinarith only [mul_nonneg small positive]

end FleetHelpers.WeakBipartiteQuadratic
