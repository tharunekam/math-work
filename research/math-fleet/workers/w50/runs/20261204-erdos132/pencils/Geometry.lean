import Mathlib

namespace PinnedPencils

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem pencil_dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private noncomputable def along (o b x : Plane) : ℝ :=
  (b 0-o 0)*(x 0-o 0)+(b 1-o 1)*(x 1-o 1)

private noncomputable def turn (o b x : Plane) : ℝ :=
  (b 0-o 0)*(x 1-o 1)-(b 1-o 1)*(x 0-o 0)

/-- The slope in the frame whose positive horizontal ray is the lens axis. -/
noncomputable def angleKey (o b x : Plane) : ℝ := turn o b x / along o b x

private theorem along_pos {o b x : Plane} (hx : x ≠ o)
    (lens : dist b x ≤ dist o b) : 0 < along o b x := by
  have polarization :
      2*along o b x = dist o b ^ 2 + dist o x ^ 2 - dist b x ^ 2 := by
    simp only [along,pencil_dist_sq]
    ring
  have bound : dist b x ^ 2 ≤ dist o b ^ 2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr lens
  have positive := pow_pos (dist_pos.mpr (Ne.symm hx)) 2
  linarith only [polarization,bound,positive]

private theorem axis_pos {o b x : Plane} (hx : x ≠ o)
    (lens : dist b x ≤ dist o b) : 0 < dist o b := by
  linarith only [dist_triangle o b x, dist_pos.mpr (Ne.symm hx), lens]

private theorem turn_flip (o x y : Plane) : turn o x y = -turn o y x := by
  unfold turn
  ring

private theorem key_order {o b x y : Plane} (hx : x ≠ o) (hy : y ≠ o)
    (lx : dist b x ≤ dist o b) (ly : dist b y ≤ dist o b) :
    (angleKey o b x < angleKey o b y ↔ 0 < turn o x y) ∧
    (angleKey o b x ≤ angleKey o b y ↔ 0 ≤ turn o x y) := by
  have px := along_pos hx lx
  have py := along_pos hy ly
  have pa := pow_pos (axis_pos hx lx) 2
  have jac : dist o b ^ 2 * turn o x y =
      turn o b y * along o b x - turn o b x * along o b y := by
    simp only [pencil_dist_sq,along,turn]
    ring
  simp only [angleKey,div_lt_div_iff₀ px py,div_le_div_iff₀ px py]
  constructor
  · constructor
    · intro h
      by_contra! neg
      have hn := mul_nonpos_of_nonneg_of_nonpos pa.le neg
      linarith only [jac,hn,h]
    · intro h
      have hp := mul_pos pa h
      linarith only [jac,hp]
  · constructor
    · intro h
      by_contra! neg
      have hn := mul_neg_of_pos_of_neg pa neg
      linarith only [jac,hn,h]
    · intro h
      have hp := mul_nonneg pa.le h
      linarith only [jac,hp]

private theorem frame_norm (o b x : Plane) :
    along o b x ^ 2 + turn o b x ^ 2 = dist o b ^ 2 * dist o x ^ 2 := by
  simp only [pencil_dist_sq,along,turn]
  ring

/-- At a fixed positive radius in the lens the angular key is injective. -/
theorem angleKey_inj {o b u u' : Plane} (hu : u ≠ o) (radius : dist o u = dist o u')
    (lu : dist b u ≤ dist o b) (lu' : dist b u' ≤ dist o b)
    (eq : angleKey o b u = angleKey o b u') : u = u' := by
  have rp : 0 < dist o u' := by rw [←radius]; exact dist_pos.mpr (Ne.symm hu)
  have hu' : u' ≠ o := Ne.symm (dist_pos.mp rp)
  have pu := along_pos hu lu
  have pu' := along_pos hu' lu'
  let t := angleKey o b u
  have a : turn o b u = t * along o b u := by
    exact (div_mul_cancel₀ _ pu.ne').symm
  have a' : turn o b u' = t * along o b u' := by
    change turn o b u' = angleKey o b u * along o b u'
    rw [eq]
    exact (div_mul_cancel₀ _ pu'.ne').symm
  have norm : along o b u ^ 2 + turn o b u ^ 2 = along o b u' ^ 2 + turn o b u' ^ 2 := by
    rw [frame_norm,frame_norm,radius]
  rw [a,a'] at norm
  have prod : (1+t^2)*(along o b u^2 - along o b u'^2)=0 := by
    linear_combination norm
  have same : along o b u=along o b u' := (sq_eq_sq₀ pu.le pu'.le).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (by positivity)))
  have vert : turn o b u=turn o b u' := by rw [a,a',same]
  have d : dist o b ^ 2 * dist u u' ^ 2 =
      (along o b u - along o b u')^2 + (turn o b u - turn o b u')^2 := by
    simp only [pencil_dist_sq,along,turn]
    ring
  rw [same,vert] at d
  have zero : dist o b ^ 2 * dist u u' ^ 2 = 0 := by simpa using d
  have du : dist u u' ^ 2 = 0 :=
    (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (axis_pos hu lu).ne')
  by_contra different
  exact (pow_pos (dist_pos.mpr different) 2).ne' du

/-- The sign of the chord comparison is the product of an oriented area
and the sum of two oriented areas. Only the compared radii must agree. -/
private theorem farther {o v u w : Plane} (radii : dist o u=dist o w)
    (orient : 0 < turn o u w*(turn o v u+turn o v w)) : dist v u<dist v w := by
  let X := (u 0-o 0)+(w 0-o 0)
  let Y := (u 1-o 1)+(w 1-o 1)
  have identity : (dist v w^2-dist v u^2)*(X^2+Y^2)=4*(turn o u w*(turn o v u+turn o v w)) := by
    have norm := congrArg (fun r : ℝ => r^2) radii
    simp only [pencil_dist_sq] at norm
    simp only [pencil_dist_sq,turn]
    dsimp [X,Y]
    linear_combination
      (2*((v 0-o 0)*((u 0-o 0)+(w 0-o 0))+
          (v 1-o 1)*((u 1-o 1)+(w 1-o 1)))-
        (((u 0-o 0)+(w 0-o 0))^2+((u 1-o 1)+(w 1-o 1))^2))*norm
  have pos : 0 < (dist v w^2-dist v u^2)*(X^2+Y^2) := by
    rw [identity]
    exact mul_pos (by norm_num) orient
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  by_contra! le
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
    (add_nonneg (sq_nonneg X) (sq_nonneg Y)))) pos

theorem further_right {o b v u u' : Plane} (hv : v ≠ o) (hu : u ≠ o)
    (radius : dist o u = dist o u') (lv : dist b v ≤ dist o b)
    (lu : dist b u ≤ dist o b) (lu' : dist b u' ≤ dist o b)
    (hvu : angleKey o b v ≤ angleKey o b u) (huu : angleKey o b u < angleKey o b u') :
    dist v u < dist v u' := by
  have rp : 0 < dist o u' := by rw [←radius]; exact dist_pos.mpr (Ne.symm hu)
  have hu' : u' ≠ o := Ne.symm (dist_pos.mp rp)
  exact farther radius (mul_pos ((key_order hu hu' lu lu').1.mp huu)
    (add_pos_of_nonneg_of_pos ((key_order hv hu lv lu).2.mp hvu)
      ((key_order hv hu' lv lu').1.mp (lt_of_le_of_lt hvu huu))))

theorem further_left {o b v u u' : Plane} (hv : v ≠ o) (hu : u ≠ o)
    (radius : dist o u = dist o u') (lv : dist b v ≤ dist o b)
    (lu : dist b u ≤ dist o b) (lu' : dist b u' ≤ dist o b)
    (huv : angleKey o b u ≤ angleKey o b v) (huu : angleKey o b u' < angleKey o b u) :
    dist v u < dist v u' := by
  have rp : 0 < dist o u' := by rw [←radius]; exact dist_pos.mpr (Ne.symm hu)
  have hu' : u' ≠ o := Ne.symm (dist_pos.mp rp)
  apply farther radius
  rw [turn_flip o u u',turn_flip o v u,turn_flip o v u']
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos ((key_order hu' hu lu' lu).1.mp huu))
    (add_neg_of_nonpos_of_neg (neg_nonpos.mpr ((key_order hu hv lu lv).2.mp huv))
      (neg_neg_of_pos ((key_order hu' hv lu' lv).1.mp (lt_of_lt_of_le huu huv))))

end PinnedPencils
