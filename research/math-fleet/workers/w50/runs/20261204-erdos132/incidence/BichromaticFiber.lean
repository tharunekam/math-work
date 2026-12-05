module
public import PlanarGram
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Max
public section

namespace Erdos132.BichromaticFiber

open Erdos132.PlanarGram Finset
open scoped Classical

set_option maxHeartbeats 1600000

private theorem dist_sq_coords (x y : Plane) :
    dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2 := PlanarGram.sqDist_coords x y

/-- Three distinct points on an open semicircle are ordered by horizontal
slope. If a disk contains the two end points and its center differs from the
semicircle center, its boundary cannot contain the middle point when the
two disks have equal radius. -/
theorem middle_strict (a u b v c w p q : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hab : a/u < b/v) (hbc : b/v < c/w)
    (rab : a^2+u^2 = b^2+v^2) (rcb : c^2+w^2 = b^2+v^2)
    (other : 0 < p^2+q^2)
    (da : p^2+q^2 ≤ 2*(a*p+u*q)) (dc : p^2+q^2 ≤ 2*(c*p+w*q)) :
    p^2+q^2 < 2*(b*p+v*q) := by
  have ab := (div_lt_div_iff₀ hu hv).mp hab
  have bc := (div_lt_div_iff₀ hv hw).mp hbc
  have ac := (div_lt_div_iff₀ hu hw).mp (hab.trans hbc)
  have denom : 0 < c*u-a*w := sub_pos.mpr ac
  let s := (c*v-b*w)/(c*u-a*w)
  let t := (b*u-a*v)/(c*u-a*w)
  have hs : 0 < s := div_pos (sub_pos.mpr bc) denom
  have ht : 0 < t := div_pos (sub_pos.mpr ab) denom
  have xb : s*a+t*c = b := by
    calc
      _ = ((c*v-b*w)*a+(b*u-a*v)*c)/(c*u-a*w) := by dsimp [s,t]; ring
      _ = b := (div_eq_iff denom.ne').mpr (by ring)
  have yb : s*u+t*w = v := by
    calc
      _ = ((c*v-b*w)*u+(b*u-a*v)*w)/(c*u-a*w) := by dsimp [s,t]; ring
      _ = v := (div_eq_iff denom.ne').mpr (by ring)
  have apart : a ≠ c ∨ u ≠ w := by
    by_contra! h
    exact (hab.trans hbc).ne (by rw [h.1,h.2])
  have gap : 0 < (a-c)^2+(u-w)^2 := by
    rcases apart with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  have hsum : 1 < s+t := by
    by_contra! h
    have lhs := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (s+t)+1 by linarith)
    have no := mul_nonneg (show 0 ≤ 1-(s+t)^2 by nlinarith only [lhs])
      (add_nonneg (sq_nonneg b) (sq_nonneg v))
    have diff := mul_pos (mul_pos hs ht) gap
    have ident : (s*a+t*c)^2+(s*u+t*w)^2 + s*t*((a-c)^2+(u-w)^2) =
        (s+t)*(s*(a^2+u^2)+t*(c^2+w^2)) := by ring
    rw [xb,yb,rab,rcb] at ident
    nlinarith only [no,diff,ident]
  have h₁ := mul_le_mul_of_nonneg_left da hs.le
  have h₂ := mul_le_mul_of_nonneg_left dc ht.le
  have h₃ := mul_pos (sub_pos.mpr hsum) other
  have bx := congrArg (fun z : ℝ => z*p) xb
  have by' := congrArg (fun z : ℝ => z*q) yb
  nlinarith only [h₁,h₂,h₃,bx,by']

private theorem same_slope (a u b v r : ℝ) (hu : 0 < u) (hv : 0 < v) (hr : 0 < r)
    (ra : a^2+u^2=r) (rb : b^2+v^2=r) (same : a/u=b/v) : a=b ∧ u=v := by
  have cross := (div_eq_div_iff hu.ne' hv.ne').mp same
  have square : (a*v)^2=(b*u)^2 := congrArg (fun z : ℝ => z^2) cross
  have eq : r*v^2=r*u^2 := calc
    r*v^2 = (a^2+u^2)*v^2 := by rw [ra]
    _ = (a*v)^2+(u*v)^2 := by ring
    _ = (b*u)^2+(u*v)^2 := by rw [square]
    _ = (b^2+v^2)*u^2 := by ring
    _ = r*u^2 := by rw [rb]
  have uv := (sq_eq_sq₀ hu.le hv.le).mp (mul_left_cancel₀ hr.ne' eq).symm
  rw [uv] at cross
  exact ⟨mul_right_cancel₀ hv.ne' cross,uv⟩

private theorem disk_support (a u p q r : ℝ) (circle : a^2+u^2=r)
    (upper : (a-p)^2+(u-q)^2 ≤ r) : p^2+q^2 ≤ 2*(a*p+u*q) := by
  nlinarith only [circle,upper]

private theorem disk_boundary (a u p q r : ℝ) (circle : a^2+u^2=r)
    (upper : (a-p)^2+(u-q)^2 = r) : p^2+q^2 = 2*(a*p+u*q) := by
  nlinarith only [circle,upper]

/-- For a red pin x, at most two blue sites can attain the cross diameter
both at x and at some other red pin. -/
theorem shared_neighbors_le_two (R B : Finset Plane) (x : Plane) (D : ℝ) (pos : 0 < D)
    (upper : ∀ y ∈ B, ∀ z ∈ R, dist y z ≤ D) :
    (B.filter fun y => dist y x = D ∧ ∃ z ∈ R, z ≠ x ∧ dist y z = D).card ≤ 2 := by
  classical
  let F := B.filter fun y => dist y x = D ∧ ∃ z ∈ R, z ≠ x ∧ dist y z = D
  change F.card ≤ 2
  obtain empty | nonempty := F.eq_empty_or_nonempty
  · simp [empty]
  let y₀ := nonempty.choose
  have hy₀ : y₀ ∈ F := nonempty.choose_spec
  obtain ⟨_,_,z,hz,hzx,_⟩ := mem_filter.mp hy₀
  let k := z 0-x 0
  let l := z 1-x 1
  let C := k^2+l^2
  let U (a : Plane) := l*(a 0-x 0)-k*(a 1-x 1)
  let V (a : Plane) := k*(a 0-x 0)+l*(a 1-x 1)
  have cpos : 0 < C := by
    change 0 < (z 0-x 0)^2+(z 1-x 1)^2
    rw [← dist_sq_coords]
    exact sq_pos_of_pos (dist_pos.mpr hzx)
  have chart (a b : Plane) :
      (U a-U b)^2+(V a-V b)^2 = C*(dist a b)^2 := by
    rw [dist_sq_coords]
    dsimp [U,V,C,k,l]
    ring
  have centered (a : Plane) : (U a)^2+(V a)^2 = C*(dist a x)^2 := by
    simpa [U,V] using chart a x
  have circle (a : Plane) (ha : a ∈ F) : (U a)^2+(V a)^2 = C*D^2 := by
    simpa only [(mem_filter.mp ha).2.1] using centered a
  have above (a : Plane) (ha : a ∈ F) : 0 < V a := by
    have ub := upper a (mem_filter.mp ha).1 z hz
    have sq := sq_le_sq' (by linarith [(dist_nonneg : 0 ≤ dist a z)] : -D ≤ dist a z) ub
    have da := (mem_filter.mp ha).2.1
    have ax : (a 0-x 0)^2+(a 1-x 1)^2 = D^2 := by rw [←dist_sq_coords,da]
    rw [dist_sq_coords] at sq
    dsimp [V,k,l]
    dsimp [C,k,l] at cpos
    nlinarith only [sq,ax,cpos]
  let slope (a : Plane) := U a / V a
  have inj : Set.InjOn slope (F : Set Plane) := by
    intro a ha b hb eq
    obtain ⟨eqU,eqV⟩ := same_slope (U a) (V a) (U b) (V b) (C*D^2)
      (above a ha) (above b hb) (mul_pos cpos (sq_pos_of_pos pos))
      (circle a ha) (circle b hb) eq
    have eqd := chart a b
    have eq0 : C*(dist a b)^2=0 := by simpa [eqU,eqV] using eqd.symm
    have dsq := (mul_eq_zero.mp eq0).resolve_left cpos.ne'
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp dsq)
  obtain ⟨a,ha,lo⟩ := F.exists_min_image slope nonempty
  obtain ⟨c,hc,hi⟩ := F.exists_max_image slope nonempty
  apply (card_le_card (t := {a,c}) ?_).trans card_le_two
  intro b hb
  by_contra bad
  have ba : b ≠ a := fun eq => bad (by simp [eq])
  have bc : b ≠ c := fun eq => bad (by simp [eq])
  have ab : slope a < slope b := (lo _ hb).lt_of_ne (fun eq => ba (inj ha hb eq).symm)
  have bc' : slope b < slope c := (hi _ hb).lt_of_ne (fun eq => bc (inj hb hc eq))
  obtain ⟨_,_,r,hr,hrx,br⟩ := mem_filter.mp hb
  have rpos : 0 < (U r)^2+(V r)^2 := by
    rw [centered]
    exact mul_pos cpos (sq_pos_of_pos (dist_pos.mpr hrx))
  have support (s : Plane) (hs : s ∈ F) : (U r)^2+(V r)^2 ≤ 2*(U s*U r+V s*V r) := by
    have ub := upper s (mem_filter.mp hs).1 r hr
    have sd := sq_le_sq' (by linarith [(dist_nonneg : 0 ≤ dist s r)] : -D ≤ dist s r) ub
    have mult := mul_le_mul_of_nonneg_left sd cpos.le
    exact disk_support _ _ _ _ _ (circle s hs) ((chart s r).trans_le mult)
  have strict := middle_strict (U a) (V a) (U b) (V b) (U c) (V c) (U r) (V r)
    (above a ha) (above b hb) (above c hc) ab bc'
    ((circle a ha).trans (circle b hb).symm) ((circle c hc).trans (circle b hb).symm)
    rpos (support a ha) (support c hc)
  have eqd := chart b r
  rw [br] at eqd
  exact (ne_of_lt strict) (disk_boundary _ _ _ _ _ (circle b hb) eqd)

end Erdos132.BichromaticFiber

#print axioms Erdos132.BichromaticFiber.middle_strict
#print axioms Erdos132.BichromaticFiber.shared_neighbors_le_two
