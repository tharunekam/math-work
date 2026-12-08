import DiameterHalfLens
import Mathlib.Tactic

namespace Erdos132.SupportingContacts
open Erdos132.PlanarGram Erdos132.DiameterLens

/-- On a right semicircle the linear functional with positive horizontal coefficient
is strictly above its chord at every intermediate height. -/
theorem middle_disk {x l m t z h Q U radius cap : ℝ}
    (px : 0<x) (pm : 0<m) (pz : 0<z) (pq : 0<Q) (lt : l<t) (th : t<h)
    (leftRadius : x^2+l^2=radius) (midRadius : m^2+t^2=radius)
    (rightRadius : z^2+h^2=radius)
    (leftCap : (x-Q)^2+(l-U)^2≤cap) (rightCap : (z-Q)^2+(h-U)^2≤cap) :
    (m-Q)^2+(t-U)^2<cap := by
  let w := (h-t)/(h-l)
  let v := (t-l)/(h-l)
  have den : 0<h-l := sub_pos.mpr (lt_trans lt th)
  have wp : 0<w := div_pos (sub_pos.mpr th) den
  have vp : 0<v := div_pos (sub_pos.mpr lt) den
  have sum : w+v=1 := by
    dsimp [w,v]
    field_simp [den.ne'] <;> ring
  have vertical : w*l+v*h=t := by
    dsimp [w,v]
    field_simp [den.ne'] <;> ring
  have norm : (w*x+v*z)^2+(w*l+v*h)^2 =
      w*(x^2+l^2)+v*(z^2+h^2)-w*v*((x-z)^2+(l-h)^2) := by
    rw [show v=1-w by linarith only [sum]]
    ring
  have diag : 0<(x-z)^2+(l-h)^2 := by
    have n : l-h≠0 := sub_ne_zero.mpr (ne_of_lt (lt_trans lt th))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero n)
  rw [leftRadius,rightRadius,vertical] at norm
  have weight : w*radius+v*radius=radius := by
    rw [← add_mul,sum,one_mul]
  rw [weight] at norm
  have short : (w*x+v*z)^2<m^2 := by
    nlinarith only [norm,midRadius,mul_pos (mul_pos wp vp) diag]
  have inner : w*x+v*z<m := by
    by_contra! h
    have prod := mul_nonneg (sub_nonneg.mpr h)
      (show 0≤w*x+v*z+m by positivity)
    nlinarith only [prod,short]
  let bound := radius+Q^2+U^2-cap
  have lb : bound≤2*(Q*x+U*l) := by
    dsimp [bound]
    nlinarith only [leftRadius,leftCap]
  have rb : bound≤2*(Q*z+U*h) := by
    dsimp [bound]
    nlinarith only [rightRadius,rightCap]
  have strong : bound<2*(Q*m+U*t) := by
    calc
      bound = w*bound+v*bound := by rw [← add_mul,sum,one_mul]
      _ ≤ w*(2*(Q*x+U*l))+v*(2*(Q*z+U*h)) :=
        add_le_add (mul_le_mul_of_nonneg_left lb wp.le) (mul_le_mul_of_nonneg_left rb vp.le)
      _ = 2*(Q*(w*x+v*z)+U*t) := by rw [← vertical]; ring
      _ < 2*(Q*m+U*t) := by linarith only [mul_lt_mul_of_pos_left inner pq]
  dsimp [bound] at strong
  nlinarith only [strong,midRadius]

private theorem horizontal_twice (p a z : Plane) :
    2*horizontal p a z=sqDist p z+sqDist p a-sqDist a z := by
  simp only [horizontal,sqDist_coords]
  ring

private theorem norm_chart (p a z : Plane) :
    (horizontal p a z)^2+(side p a z)^2=sqDist p a*sqDist p z := by
  have h := chart_distance p a p z
  rw [show horizontal p a p=0 by simp [horizontal],
      show side p a p=0 by simp [side]] at h
  simpa using h

/-- A support disk at p contains all defining centers Q. Every selected site is on
the same p-circle, within the prescribed disk about a, and touches some disk in Q.
The parameters E and r are squared distances in the original PlanarGram plane. -/
theorem two_boundary_contacts (S : Finset Plane) (Q : Set Plane) (p a : Plane) (E r : ℝ)
    (distinct : p≠a) (different : E≠r) (inward : r<E+sqDist p a)
    (support : ∀ q∈Q, sqDist a q≤sqDist p a)
    (radius : ∀ z∈S, sqDist p z=E) (near : ∀ z∈S, sqDist a z≤r)
    (disks : ∀ z∈S, ∀ q∈Q, sqDist z q≤r)
    (boundary : ∀ z∈S, ∃ q∈Q, sqDist z q=r) : S.card≤2 := by
  classical
  have scale := sqDist_pos distinct
  have pos (z : Plane) (hz : z∈S) : 0<horizontal p a z := by
    have dot := horizontal_twice p a z
    rw [radius z hz] at dot
    linarith only [dot,inward,near z hz]
  have common (z : Plane) (hz : z∈S) :
      (horizontal p a z)^2+(side p a z)^2=sqDist p a*E := by
    simpa only [radius z hz] using norm_chart p a z
  have inject {z w : Plane} (hz : z∈S) (hw : w∈S) (eq : side p a z=side p a w) : z=w := by
    have first := common z hz
    rw [eq] at first
    have px := pos z hz
    have pw := pos w hw
    have same : horizontal p a z=horizontal p a w := by
      rcases lt_trichotomy (horizontal p a z) (horizontal p a w) with h | h | h
      · have prod := mul_pos (sub_pos.mpr h) (add_pos px pw)
        nlinarith only [prod,first,common w hw]
      · exact h
      · have prod := mul_pos (sub_pos.mpr h) (add_pos px pw)
        nlinarith only [prod,first,common w hw]
    by_contra diff
    have length := chart_distance p a z w
    rw [eq,same] at length
    nlinarith only [length,mul_pos scale (sqDist_pos diff)]
  by_cases nonempty : S.Nonempty
  · obtain ⟨l,hl,small⟩ := S.exists_min_image (side p a) nonempty
    obtain ⟨h,hh,large⟩ := S.exists_max_image (side p a) nonempty
    have sub : S⊆{l,h} := by
      intro z hz
      by_contra missing
      have zl : z≠l := by intro e; exact missing (by simp [e])
      have zh : z≠h := by intro e; exact missing (by simp [e])
      have below : side p a l<side p a z :=
        lt_of_le_of_ne (small z hz) (fun e => zl (inject hz hl e.symm))
      have above : side p a z<side p a h :=
        lt_of_le_of_ne (large z hz) (fun e => zh (inject hz hh e))
      obtain ⟨q,hq,touch⟩ := boundary z hz
      have pq : p≠q := by
        intro e
        subst q
        have rev : sqDist z p=sqDist p z := by simp only [sqDist,dist_comm z p]
        rw [rev,radius z hz] at touch
        exact different touch
      have inwardQ : 0<horizontal p a q := by
        linarith only [horizontal_twice p a q,sqDist_pos pq,support q hq]
      have cap (b : Plane) (hb : b∈S) :
          (horizontal p a b-horizontal p a q)^2+(side p a b-side p a q)^2≤sqDist p a*r := by
        rw [chart_distance]
        exact mul_le_mul_of_nonneg_left (disks b hb q hq) scale.le
      have smaller := middle_disk (pos l hl) (pos z hz) (pos h hh) inwardQ below above
        (common l hl) (common z hz) (common h hh) (cap l hl) (cap h hh)
      rw [chart_distance,touch] at smaller
      exact (lt_irrefl _) smaller
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · have empty : S=∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp [empty]

end Erdos132.SupportingContacts

#print axioms Erdos132.SupportingContacts.middle_disk
#print axioms Erdos132.SupportingContacts.two_boundary_contacts
