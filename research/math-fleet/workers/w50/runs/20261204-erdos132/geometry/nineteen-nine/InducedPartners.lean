import Mathlib

namespace Erdos132.InducedPartners

abbrev Point := ℝ × ℝ
def sq (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def X (u v p : Point) : ℝ := (p.1-u.1)*(v.1-u.1)+(p.2-u.2)*(v.2-u.2)
def Y (u v p : Point) : ℝ := (v.1-u.1)*(p.2-u.2)-(v.2-u.2)*(p.1-u.1)

theorem four_cross_sum (u v a b : Point) :
    sq u a+sq u b+sq v a+sq v b = sq u v+sq a b+
    (u.1+v.1-a.1-b.1)^2+(u.2+v.2-a.2-b.2)^2 := by unfold sq; ring

private theorem same_chart (u v a b : Point) (pos : 0 < sq u v)
    (hx : X u v a = X u v b) (hy : Y u v a = Y u v b) : a=b := by
  have e : (X u v a-X u v b)^2+(Y u v a-Y u v b)^2 = sq u v*sq a b := by
    unfold X Y sq
    ring
  rw [hx,hy] at e
  have zero : sq a b=0 := (mul_eq_zero.mp (show sq u v*sq a b=0 by simpa using e.symm)).resolve_left pos.ne'
  unfold sq at zero
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (a.1-b.1), sq_nonneg (a.2-b.2)]
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (a.1-b.1), sq_nonneg (a.2-b.2)]

theorem three_common (u v a b c : Point) {L : ℝ} (base : 0 < sq u v)
    (ha : sq u a=L ∧ sq v a=L) (hb : sq u b=L ∧ sq v b=L)
    (hc : sq u c=L ∧ sq v c=L) (ab : a≠b) (ac : a≠c) : b=c := by
  have frame (p : Point) (h : sq u p=L ∧ sq v p=L) :
      2*X u v p=sq u v ∧ (X u v p)^2+(Y u v p)^2=sq u v*L := by
    constructor
    · have e : 2*X u v p=sq u v+sq u p-sq v p := by unfold X sq; ring
      linarith [h.1,h.2]
    · rw [← h.1]
      unfold X Y sq
      ring
  obtain ⟨ax,ay⟩ := frame a ha
  obtain ⟨bx,by'⟩ := frame b hb
  obtain ⟨cx,cy⟩ := frame c hc
  have bx' : X u v b=X u v a := by linarith
  have cx' : X u v c=X u v a := by linarith
  rw [bx'] at by'
  rw [cx'] at cy
  have opp (p : Point) (other : a≠p) (px : X u v p=X u v a)
      (s : (Y u v a)^2=(Y u v p)^2) : Y u v a+Y u v p=0 := by
    have f : (Y u v a-Y u v p)*(Y u v a+Y u v p)=0 := by nlinarith
    apply (mul_eq_zero.mp f).resolve_left
    intro eq
    exact other (same_chart u v a p base px.symm (sub_eq_zero.mp eq))
  have bopp := opp b ab bx' (by linarith)
  have copp := opp c ac cx' (by linarith)
  exact same_chart u v b c base (bx'.trans cx'.symm) (by linarith)

theorem rigid_cross (u v a b : Point) {L : ℝ}
    (equal : sq a b=sq u v) (gap : 2*L ≤ sq u v)
    (h : sq u a≤L ∧ sq u b≤L ∧ sq v a≤L ∧ sq v b≤L) :
    (sq u a=L ∧ sq v a=L) ∧ (sq u b=L ∧ sq v b=L) := by
  obtain ⟨p,q,r,s⟩ := h
  have t := four_cross_sum u v a b
  have x := sq_nonneg (u.1+v.1-a.1-b.1)
  have y := sq_nonneg (u.2+v.2-a.2-b.2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Two distinct induced partners force a strict bound on the squared diameter. -/
theorem two_partner_gap (u v a b c d : Point) {L : ℝ} (pos : 0 < sq u v)
    (e : sq a b=sq u v) (f : sq c d=sq u v)
    (h : sq u a≤L ∧ sq u b≤L ∧ sq v a≤L ∧ sq v b≤L)
    (k : sq u c≤L ∧ sq u d≤L ∧ sq v c≤L ∧ sq v d≤L)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : sq u v < 2*L := by
  by_contra! gap
  obtain ⟨ha,hb⟩ := rigid_cross u v a b e gap h
  obtain ⟨hc,_⟩ := rigid_cross u v c d f gap k
  exact bc (three_common u v a b c pos ha hb hc ab ac)

theorem acute_spokes (p a b : Point) {L D : ℝ} (ha : sq p a=L) (hb : sq p b=L)
    (diam : sq a b≤D) (gap : D<2*L) : 0 < X p a b := by
  have e : 2*X p a b=sq p a+sq p b-sq a b := by unfold X sq; ring
  linarith

/-- In square coordinates, sort the absolute coordinate magnitudes as v ≤ u.
Both extreme squared distances to square vertices avoid the open interval (2,4). -/
theorem square_location {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (a : 1+u^2+v^2+2*u ≤ 2 ∨ 1+u^2+v^2+2*u=4)
    (b : 1+u^2+v^2+2*v ≤ 2 ∨ 1+u^2+v^2+2*v=4) :
    u^2+v^2+2*u ≤ 1 ∨ (u=1 ∧ v=0) ∨ (u=v ∧ 2*u^2+2*u=3) := by
  rcases a with low | high
  · exact Or.inl (by linarith)
  rcases b with low | high'
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · have same : u=v := by linarith
    exact Or.inr (Or.inr ⟨same, by rw [← same] at high; linarith⟩)

theorem pocket_short {u v x y : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u)
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (pocket : u^2+v^2+2*u ≤ 1) : (u-x)^2+(v-y)^2 < 4 := by
  have small : v < 1/2 := by
    by_contra! h
    nlinarith [sq_nonneg u, sq_nonneg (v-1/2)]
  have a := mul_nonneg (show 0 ≤ 1+x by linarith [hx.1])
    (show 0 ≤ 2*u+1-x by linarith [hx.2])
  have b := mul_nonneg (show 0 ≤ 1+y by linarith [hy.1])
    (show 0 ≤ 2*v+1-y by linarith [hy.2])
  nlinarith

/-- Distinct additional square tips have a forbidden distance, either inside
the open gap or above the diameter. The displayed quantities are squared. -/
theorem incompatible_tips {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1)
    (tip : 2*u^2+2*u=3) : 2 < 4*u^2 ∧ 4*u^2 < 4 ∧ 4 < 8*u^2 := by
  have lt : u < 1 := by
    by_contra! h
    have eq : u=1 := by linarith
    rw [eq] at tip
    norm_num at tip
  have bound := mul_pos (show 0 < 1-u by linarith) (show 0 < 1+u by linarith)
  exact ⟨by linarith, by nlinarith, by linarith⟩

#print axioms square_location
#print axioms pocket_short
#print axioms incompatible_tips

/-- A unit-diameter leaf attached to the origin, with the other two vertices
of an equilateral diameter triangle at (1,0) and (1/2,√3/2), is strictly
above the horizontal line through the triangle's circumcenter. -/
theorem triangle_leaf_height {p q : ℝ} (unit : p^2+q^2=1)
    (near : (p-1/2)^2+(q-Real.sqrt 3/2)^2 ≤ 1/2) : Real.sqrt 3/6 < q := by
  have rt : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have pbound : p ≤ 1 := by nlinarith [sq_nonneg q, sq_nonneg (p-1)]
  have dot : 3/2 ≤ p+Real.sqrt 3*q := by nlinarith
  by_contra! low
  have prod := mul_le_mul_of_nonneg_left low pos.le
  have bound : Real.sqrt 3*q ≤ 1/2 := by nlinarith
  have ep : p=1 := by linarith
  have eq : q=0 := by
    apply sq_eq_zero_iff.mp
    rw [ep] at unit
    linarith
  rw [ep,eq] at dot
  norm_num at dot

/-- A pair separated by at least 120 degrees and lying at least this far
from the circumcenter has squared separation strictly bigger than one half. -/
theorem triangle_leaf_pair {r s t : ℝ} (hr : 1-1/Real.sqrt 3 ≤ r)
    (hs : 1-1/Real.sqrt 3 ≤ s) (angle : r^2+s^2+r*s ≤ t) : 1/2 < t := by
  have rt : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have rtpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have inv : 1/Real.sqrt 3 = Real.sqrt 3/3 := by
    apply (div_eq_iff rtpos.ne').2
    nlinarith
  rw [inv] at hr hs
  have lo : 0 ≤ 1-Real.sqrt 3/3 := by nlinarith [sq_nonneg (Real.sqrt 3-3)]
  have hr' : 0 ≤ r := le_trans lo hr
  have hs' : 0 ≤ s := le_trans lo hs
  have a := mul_le_mul hr hr lo hr'
  have b := mul_le_mul hs hs lo hs'
  have c := mul_le_mul hr hs lo hr'
  have strict : Real.sqrt 3 < 7/4 := by nlinarith [sq_nonneg (Real.sqrt 3-7/4)]
  nlinarith

#print axioms triangle_leaf_height
#print axioms triangle_leaf_pair

#print axioms four_cross_sum
#print axioms three_common
#print axioms rigid_cross
#print axioms two_partner_gap
#print axioms acute_spokes

end Erdos132.InducedPartners
