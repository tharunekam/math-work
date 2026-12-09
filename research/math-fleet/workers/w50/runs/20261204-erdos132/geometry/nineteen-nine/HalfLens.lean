import Mathlib

namespace Erdos132.HalfLens

abbrev Point := ℝ × ℝ

def sq (a b : Point) : ℝ := (a.1-b.1)^2 + (a.2-b.2)^2

def along (u v z : Point) : ℝ :=
  (z.1-u.1)*(v.1-u.1) + (z.2-u.2)*(v.2-u.2)

def side (u v z : Point) : ℝ :=
  (v.1-u.1)*(z.2-u.2) - (v.2-u.2)*(z.1-u.1)

private theorem strict_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a^2 < b^2 := by
  nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]

private theorem upper_order {D x y z t : ℝ} (hz : 0 < z) (hzD : z < D)
    (ht : 0 ≤ t) (hty : t ≤ y) (hu : x^2+y^2 ≤ D^2)
    (hv : (D-x)^2+y^2 ≤ D^2) : (x-z)^2+(y-t)^2 < D^2 := by
  have hyt : (y-t)^2 ≤ y^2 := by
    nlinarith [mul_nonneg ht (show 0 ≤ 2*y-t by linarith)]
  by_cases h : z ≤ x
  · have hsq := strict_sq (sub_nonneg.mpr h) (show x-z < x by linarith)
    linarith
  · have hsq := strict_sq (show 0 ≤ z-x by linarith) (show z-x < D-x by linarith)
    nlinarith

private theorem upper {D x y z t : ℝ}
    (hx : 0 < x) (hxD : x < D) (hz : 0 < z) (hzD : z < D)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hu : x^2+y^2 ≤ D^2) (hv : (D-x)^2+y^2 ≤ D^2)
    (gu : z^2+t^2 ≤ D^2) (gv : (D-z)^2+t^2 ≤ D^2) : (x-z)^2+(y-t)^2 < D^2 := by
  rcases le_total t y with h | h
  · exact upper_order hz hzD ht h hu hv
  · nlinarith [upper_order hx hxD hy h gu gv]

theorem cartesian {D x y z t : ℝ}
    (hx : 0 < x) (hxD : x < D) (hz : 0 < z) (hzD : z < D)
    (same : 0 ≤ y*t) (hu : x^2+y^2 ≤ D^2) (hv : (D-x)^2+y^2 ≤ D^2)
    (gu : z^2+t^2 ≤ D^2) (gv : (D-z)^2+t^2 ≤ D^2) : (x-z)^2+(y-t)^2 < D^2 := by
  rcases (mul_nonneg_iff.mp same) with h | h
  · exact upper hx hxD hz hzD h.1 h.2 hu hv gu gv
  · have h' := upper (y := -y) (t := -t) hx hxD hz hzD
        (by linarith [h.1]) (by linarith [h.2]) (by nlinarith) (by nlinarith)
        (by nlinarith) (by nlinarith)
    nlinarith

private theorem lens_coordinates (u v p : Point) (hp : 0 < sq u p) (hq : 0 < sq v p)
    (hu : sq u p ≤ sq u v) (hv : sq v p ≤ sq u v) :
    0 < along u v p ∧ along u v p < sq u v ∧
    (along u v p)^2+(side u v p)^2 ≤ (sq u v)^2 ∧
    (sq u v-along u v p)^2+(side u v p)^2 ≤ (sq u v)^2 := by
  have cosid : 2*along u v p = sq u v+sq u p-sq v p := by unfold along sq; ring
  have fid : (along u v p)^2+(side u v p)^2 = sq u v*sq u p := by unfold along side sq; ring
  have gid : (sq u v-along u v p)^2+(side u v p)^2 = sq u v*sq v p := by unfold along side sq; ring
  have base : 0 ≤ sq u v := by linarith
  exact ⟨by linarith, by linarith, by rw [fid, pow_two]; exact mul_le_mul_of_nonneg_left hu base,
    by rw [gid, pow_two]; exact mul_le_mul_of_nonneg_left hv base⟩

/-- Every second segment at least as long as uv crosses its line strictly if all
four cross distances are bounded by uv and have positive length. -/
theorem opposite_sides (u v a b : Point)
    (ua : 0 < sq u a) (va : 0 < sq v a) (ub : 0 < sq u b) (vb : 0 < sq v b)
    (ua' : sq u a ≤ sq u v) (va' : sq v a ≤ sq u v)
    (ub' : sq u b ≤ sq u v) (vb' : sq v b ≤ sq u v)
    (long : sq u v ≤ sq a b) : side u v a * side u v b < 0 := by
  by_contra! same
  obtain ⟨ax,ax',ap,aq⟩ := lens_coordinates u v a ua va ua' va'
  obtain ⟨bx,bx',bp,bq⟩ := lens_coordinates u v b ub vb ub' vb'
  have small := cartesian ax ax' bx bx' same ap aq bp bq
  have identity : (along u v a-along u v b)^2+(side u v a-side u v b)^2 =
      sq u v*sq a b := by unfold along side sq; ring
  rw [identity, pow_two] at small
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left long (le_trans ua.le ua'))) small

/-- A 17-site partition whose two closed halves have size at most ten. -/
theorem cut_counts {left right axis : ℕ} (total : left+right+axis=17)
    (hl : left+axis ≤ 10) (hr : right+axis ≤ 10) :
    7 ≤ left ∧ 7 ≤ right ∧ axis ≤ 3 := by omega

#print axioms cartesian
#print axioms opposite_sides
#print axioms cut_counts

end Erdos132.HalfLens
