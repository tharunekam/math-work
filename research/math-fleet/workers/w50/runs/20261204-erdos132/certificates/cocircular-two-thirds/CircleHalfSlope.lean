import CircleCalculus

namespace Erdos132.CircleHalfSlope

open Erdos132.CircleCalculus

noncomputable section

def quad (A b c : ℝ) := -3*b^2*c^2+2*A*b*c+(4*b^2+A^2-1)

/-- At mean-value points of a grid edge (2,1), the cosine has at most two values. -/
theorem half_speed_root (A b x : ℝ) (lo : -1 < argument A b x) (hi : argument A b x < 1)
    (half : 4*(speed A b x)^2=1) : quad A b (Real.cos x)=0 := by
  let D := 1-(argument A b x)^2
  have hp : 0 < D := by
    dsimp [D]
    nlinarith [mul_pos (show 0 < 1-argument A b x by linarith)
      (show 0 < 1+argument A b x by linarith)]
  have root : Real.sqrt D ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hcalc : 4*(b*Real.sin x)^2=D := by
    calc
      4*(b*Real.sin x)^2 = (4*(speed A b x)^2) * (Real.sqrt D)^2 := by
        change 4*(b*Real.sin x)^2 = (4*((b*Real.sin x)/Real.sqrt D)^2) * (Real.sqrt D)^2
        field_simp [root] <;> ring
      _ = D := by rw [half, one_mul, Real.sq_sqrt hp.le]
  have trig : (Real.sin x)^2=1-(Real.cos x)^2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [mul_pow, trig] at hcalc
  dsimp [D,argument] at hcalc
  unfold quad
  nlinarith

theorem at_most_two_roots (A b u v w : ℝ) (hb : b ≠ 0)
    (hu : quad A b u=0) (hv : quad A b v=0) (hw : quad A b w=0)
    (huv : u≠v) (hvw : v≠w) : u=w := by
  unfold quad at hu hv hw
  have left : (u-v)*(-3*b^2*(u+v)+2*A*b)=0 := by linear_combination hu - hv
  have right : (v-w)*(-3*b^2*(v+w)+2*A*b)=0 := by linear_combination hv - hw
  have a := (mul_eq_zero.mp left).resolve_left (sub_ne_zero.mpr huv)
  have d := (mul_eq_zero.mp right).resolve_left (sub_ne_zero.mpr hvw)
  have product : (-3*b^2)*(u-w)=0 := by linear_combination a - d
  have nonzero : -3*b^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hb)
  exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left nonzero)

theorem at_most_two_half_speeds (A b x y z : ℝ) (hb : b ≠ 0)
    (regular : ∀ q ∈ ({x,y,z} : Finset ℝ), -1 < argument A b q ∧ argument A b q < 1)
    (half : ∀ q ∈ ({x,y,z} : Finset ℝ), 4*(speed A b q)^2=1)
    (xy : Real.cos x ≠ Real.cos y) (yz : Real.cos y ≠ Real.cos z) :
    Real.cos x=Real.cos z := by
  classical
  have root (q : ℝ) (h : q ∈ ({x,y,z} : Finset ℝ)) : quad A b (Real.cos q)=0 :=
    half_speed_root A b q (regular q h).1 (regular q h).2 (half q h)
  exact at_most_two_roots A b _ _ _ hb (root x (by simp)) (root y (by simp)) (root z (by simp)) xy yz

theorem inner_order_at_most_23 (t E gapLength gaps short : ℕ)
    (hs : t/2 ≤ E) (hc : E ≤ gaps+2) (hshort : short≤4)
    (hcost : 3*gaps≤gapLength+short) (hvar : gapLength ≤ t) : t ≤ 23 := by omega

#print axioms half_speed_root
#print axioms at_most_two_roots
#print axioms at_most_two_half_speeds
#print axioms inner_order_at_most_23

end

end Erdos132.CircleHalfSlope
