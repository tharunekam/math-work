import PlanarGram
import Mathlib.Tactic

namespace Erdos132.DiameterLens
open Erdos132.PlanarGram

noncomputable def horizontal (p q z : Plane) : ℝ :=
  (q 0-p 0)*(z 0-p 0)+(q 1-p 1)*(z 1-p 1)

noncomputable def side (p q z : Plane) : ℝ :=
  (q 0-p 0)*(z 1-p 1)-(q 1-p 1)*(z 0-p 0)

/-- Other sites inside both disks about the given unit pair. -/
def LensSite (p q z : Plane) : Prop :=
  sqDist p z≤1 ∧ sqDist q z≤1 ∧ p≠z ∧ q≠z

theorem chart_distance (p q x y : Plane) :
    (horizontal p q x-horizontal p q y)^2+(side p q x-side p q y)^2=
      sqDist p q*sqDist x y := by
  simp only [horizontal,side,sqDist_coords]
  ring

private theorem chart_of_site {p q z : Plane} (pq : sqDist p q=1) (hz : LensSite p q z) :
    0<horizontal p q z ∧ horizontal p q z<1 ∧
    (horizontal p q z)^2+(side p q z)^2≤1 ∧
    (1-horizontal p q z)^2+(side p q z)^2≤1 := by
  obtain ⟨zp,zq,dp,dq⟩ := hz
  have dot : 2*horizontal p q z=sqDist p z+sqDist p q-sqDist q z := by
    simp only [horizontal,sqDist_coords]
    ring
  rw [pq] at dot
  have left := chart_distance p q p z
  have right := chart_distance p q q z
  have p0 : horizontal p q p=0 := by simp [horizontal]
  have ps : side p q p=0 := by simp [side]
  have q1 : horizontal p q q=1 := by
    rw [← pq]
    simp only [horizontal,sqDist_coords]
    ring
  have qs : side p q q=0 := by simp only [side]; ring
  rw [p0,ps,pq,one_mul] at left
  rw [q1,qs,pq,one_mul] at right
  exact ⟨by linarith only [dot,sqDist_pos dp,zq],
    by linarith only [dot,sqDist_pos dq,zp],
    by nlinarith only [left,zp],by nlinarith only [right,zq]⟩

private theorem ordered_vertical {s t : ℝ} (ord : s≤t) (same : 0≤s*t) :
    (s-t)^2≤t^2 ∨ (s-t)^2≤s^2 := by
  by_cases hs : 0≤s
  · left
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr ord),sq_nonneg s]
  · have ht : t≤0 := by
      by_contra! h
      exact (not_lt_of_ge same) (mul_neg_of_neg_of_pos (lt_of_not_ge hs) h)
    right
    nlinarith only [mul_nonneg (neg_nonneg.mpr ht) (sub_nonneg.mpr ord),sq_nonneg t]

private theorem vertical_bound {s t : ℝ} (same : 0≤s*t) :
    (s-t)^2≤t^2 ∨ (s-t)^2≤s^2 := by
  rcases le_total s t with h | h
  · exact ordered_vertical h same
  · rcases ordered_vertical h (by simpa only [mul_comm] using same) with h | h
    · right
      nlinarith only [h]
    · left
      nlinarith only [h]

private theorem upper_half_bound {x y s t : ℝ}
    (lo : 0<x) (hi : x<1) (left : y^2+t^2≤1) (right : (1-y)^2+t^2≤1)
    (height : (s-t)^2≤t^2) : (x-y)^2+(s-t)^2<1 := by
  by_cases h : x≤y
  · have positive := mul_pos lo (show 0<2*y-x by linarith only [h,lo])
    nlinarith only [positive,height,left]
  · have positive := mul_pos (sub_pos.mpr hi) (show 0<1+x-2*y by linarith only [h,hi])
    nlinarith only [positive,height,right]

/-- The line of an ordinary unit pair strictly separates the two endpoints of
every top-two edge inside its two disks. The normal chart uses no choices. -/
theorem opposite_sides {p q x y : Plane} (pq : sqDist p q=1)
    (hx : LensSite p q x) (hy : LensSite p q y) (edge : 1≤sqDist x y) :
    side p q x*side p q y<0 := by
  obtain ⟨lx,ux,xl,xr⟩ := chart_of_site pq hx
  obtain ⟨ly,uy,yl,yr⟩ := chart_of_site pq hy
  have distance := chart_distance p q x y
  rw [pq,one_mul] at distance
  by_contra! same
  rcases vertical_bound same with h | h
  · have small := upper_half_bound lx ux yl yr h
    linarith only [distance,small,edge]
  · have rev : (side p q y-side p q x)^2≤(side p q x)^2 := by nlinarith only [h]
    have small := upper_half_bound ly uy xl xr rev
    nlinarith only [distance,small,edge]

/-- A three-vertex top-two cycle forbids a unit pair whose two sites are each
distinct from all three cycle vertices and lie in their unit disks. -/
theorem three_centers {p q a b c : Plane} (pq : sqDist p q=1)
    (ha : LensSite p q a) (hb : LensSite p q b) (hc : LensSite p q c)
    (ab : 1≤sqDist a b) (ac : 1≤sqDist a c) (bc : 1≤sqDist b c) : False := by
  have first := opposite_sides pq ha hb ab
  have second := opposite_sides pq ha hc ac
  have third := opposite_sides pq hb hc bc
  by_cases sign : side p q a<0
  · have bp : 0<side p q b := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sign.le h)) first
    have cp : 0<side p q c := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos sign.le h)) second
    exact (not_lt_of_ge (mul_nonneg bp.le cp.le)) third
  · have ap : 0≤side p q a := le_of_not_gt sign
    have bn : side p q b<0 := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg ap h)) first
    have cn : side p q c<0 := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg ap h)) second
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos bn.le cn.le)) third

end Erdos132.DiameterLens

#print axioms Erdos132.DiameterLens.chart_distance
#print axioms Erdos132.DiameterLens.opposite_sides
#print axioms Erdos132.DiameterLens.three_centers
