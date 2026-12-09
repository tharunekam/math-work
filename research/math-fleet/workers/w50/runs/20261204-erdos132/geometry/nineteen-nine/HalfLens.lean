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

private theorem upper_order {D K x y z t : ℝ} (hz : 0 < z) (hzD : z < D)
    (ht : 0 ≤ t) (hty : t ≤ y) (hu : x^2+y^2 ≤ K)
    (hv : (D-x)^2+y^2 ≤ K) : (x-z)^2+(y-t)^2 < K := by
  have hyt : (y-t)^2 ≤ y^2 := by
    nlinarith [mul_nonneg ht (show 0 ≤ 2*y-t by linarith)]
  by_cases h : z ≤ x
  · have hsq := strict_sq (sub_nonneg.mpr h) (show x-z < x by linarith)
    linarith
  · have hsq := strict_sq (show 0 ≤ z-x by linarith) (show z-x < D-x by linarith)
    nlinarith

private theorem upper {D K x y z t : ℝ}
    (hx : 0 < x) (hxD : x < D) (hz : 0 < z) (hzD : z < D)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hu : x^2+y^2 ≤ K) (hv : (D-x)^2+y^2 ≤ K)
    (gu : z^2+t^2 ≤ K) (gv : (D-z)^2+t^2 ≤ K) : (x-z)^2+(y-t)^2 < K := by
  rcases le_total t y with h | h
  · exact upper_order hz hzD ht h hu hv
  · nlinarith [upper_order hx hxD hy h gu gv]

theorem cartesian {D K x y z t : ℝ}
    (hx : 0 < x) (hxD : x < D) (hz : 0 < z) (hzD : z < D)
    (same : 0 ≤ y*t) (hu : x^2+y^2 ≤ K) (hv : (D-x)^2+y^2 ≤ K)
    (gu : z^2+t^2 ≤ K) (gv : (D-z)^2+t^2 ≤ K) : (x-z)^2+(y-t)^2 < K := by
  rcases (mul_nonneg_iff.mp same) with h | h
  · exact upper hx hxD hz hzD h.1 h.2 hu hv gu gv
  · have h' := upper (K := K) (y := -y) (t := -t) hx hxD hz hzD
        (by linarith [h.1]) (by linarith [h.2]) (by nlinarith) (by nlinarith)
        (by nlinarith) (by nlinarith)
    nlinarith

/-- In either closed half of a lens, distances between two further sites are
strictly less than the common squared bound on the four cross distances. -/
theorem same_side_short (u v a b : Point) {L : ℝ}
    (ua : 0 < sq u a) (va : 0 < sq v a) (ub : 0 < sq u b) (vb : 0 < sq v b)
    (ua' : sq u a ≤ L) (va' : sq v a ≤ L)
    (ub' : sq u b ≤ L) (vb' : sq v b ≤ L)
    (baseline : L ≤ sq u v) (same : 0 ≤ side u v a * side u v b) : sq a b < L := by
  have frame (p : Point) (hp : 0 < sq u p) (hq : 0 < sq v p)
      (hu : sq u p ≤ L) (hv : sq v p ≤ L) :
      0 < along u v p ∧ along u v p < sq u v ∧
      (along u v p)^2+(side u v p)^2 ≤ sq u v*L ∧
      (sq u v-along u v p)^2+(side u v p)^2 ≤ sq u v*L := by
    have cosid : 2*along u v p = sq u v+sq u p-sq v p := by unfold along sq; ring
    have fid : (along u v p)^2+(side u v p)^2 = sq u v*sq u p := by unfold along side sq; ring
    have gid : (sq u v-along u v p)^2+(side u v p)^2 = sq u v*sq v p := by unfold along side sq; ring
    have base : 0 ≤ sq u v := by linarith
    exact ⟨by linarith, by linarith, by rw [fid]; exact mul_le_mul_of_nonneg_left hu base,
      by rw [gid]; exact mul_le_mul_of_nonneg_left hv base⟩
  obtain ⟨ax,ax',ap,aq⟩ := frame a ua va ua' va'
  obtain ⟨bx,bx',bp,bq⟩ := frame b ub vb ub' vb'
  have small := cartesian ax ax' bx bx' same ap aq bp bq
  have identity : (along u v a-along u v b)^2+(side u v a-side u v b)^2 =
      sq u v*sq a b := by unfold along side sq; ring
  rw [identity] at small
  by_contra! h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ sq u v))) small

/-- Every segment reaching the cross-distance bound has endpoints on opposite
open sides of the baseline. This includes a diameter baseline with a smaller bound. -/
theorem opposite_sides (u v a b : Point) {L : ℝ}
    (ua : 0 < sq u a) (va : 0 < sq v a) (ub : 0 < sq u b) (vb : 0 < sq v b)
    (ua' : sq u a ≤ L) (va' : sq v a ≤ L)
    (ub' : sq u b ≤ L) (vb' : sq v b ≤ L)
    (baseline : L ≤ sq u v) (long : L ≤ sq a b) : side u v a * side u v b < 0 := by
  by_contra! same
  exact (not_lt_of_ge long) (same_side_short u v a b ua va ub vb ua' va' ub' vb' baseline same)

/-- A 17-site partition whose two closed halves have size at most ten. -/
theorem cut_counts {left right axis : ℕ} (total : left+right+axis=17)
    (hl : left+axis ≤ 10) (hr : right+axis ≤ 10) :
    7 ≤ left ∧ 7 ≤ right ∧ axis ≤ 3 := by omega

#print axioms same_side_short
#print axioms cartesian
#print axioms opposite_sides
#print axioms cut_counts

end Erdos132.HalfLens
