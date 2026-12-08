import CircleChordProgressions

namespace Erdos132.DiameterFrame

open Erdos132.CircleChordProgressions (sq sq_pos)

def dot (u v : ℂ) : ℝ := u.re*v.re + u.im*v.im
def det (u v : ℂ) : ℝ := u.re*v.im - u.im*v.re

def coordinates (o v p : ℂ) : ℂ := ⟨dot (p-o) v, det v (p-o)⟩

theorem coordinates_sq (o v p q : ℂ) :
    sq (coordinates o v p-coordinates o v q)=sq v*sq (p-q) := by
  simp only [coordinates,dot,det,sq,Complex.sub_re,Complex.sub_im]
  ring

theorem coordinates_det (o v a b c : ℂ) :
    det (coordinates o v b-coordinates o v a) (coordinates o v c-coordinates o v a)=
      sq v*det (b-a) (c-a) := by
  simp only [coordinates,dot,det,sq,Complex.sub_re,Complex.sub_im]
  ring

theorem coordinates_origin (o v : ℂ) : coordinates o v o=0 := by
  apply Complex.ext <;> simp [coordinates,dot,det]

theorem coordinates_other (a b : ℂ) : coordinates a (b-a) b=⟨sq (b-a),0⟩ := by
  apply Complex.ext <;> simp [coordinates,dot,det,sq] <;> ring

theorem horizontal_pos {a b p : ℂ} (other : p≠a) (bound : sq (p-b)≤sq (b-a)) :
    0 < (coordinates a (b-a) p).re := by
  have h : 2*(coordinates a (b-a) p).re=sq (p-a)+sq (b-a)-sq (p-b) := by
    simp only [coordinates,dot,sq,Complex.sub_re,Complex.sub_im]
    ring
  linarith only [h,bound,sq_pos (sub_ne_zero.mpr other)]

theorem horizontal_lt {a b p : ℂ} (other : p≠b) (bound : sq (p-a)≤sq (b-a)) :
    (coordinates a (b-a) p).re < sq (b-a) := by
  have h : 2*(sq (b-a)-(coordinates a (b-a) p).re)=sq (p-b)+sq (b-a)-sq (p-a) := by
    simp only [coordinates,dot,sq,Complex.sub_re,Complex.sub_im]
    ring
  linarith only [h,bound,sq_pos (sub_ne_zero.mpr other)]

/-- A farthest point b from z has a strictly supporting real linear form
on every different point w of the same closed disk. -/
theorem strictly_supported {z b w : ℂ} (ne : b≠w) (bound : sq (w-z)≤sq (b-z)) :
    0 < dot (b-z) (b-w) := by
  have h : 2*dot (b-z) (b-w)=sq (b-z)-sq (w-z)+sq (b-w) := by
    simp only [dot,sq,Complex.sub_re,Complex.sub_im]
    ring
  linarith only [h,bound,sq_pos (sub_ne_zero.mpr ne)]

private theorem no_ray {a b u : ℂ} (ax : 0<a.re) (ordered : a.re≤b.re)
    (support0 : 0<dot u a) (supportB : 0<dot u (a-b)) : det a b≠0 := by
  intro bad
  have exact_id : a.re*dot u (a-b)+(b.re-a.re)*dot u a = -u.im*det a b := by
    simp only [dot,det,Complex.sub_re,Complex.sub_im]
    ring
  rw [bad,mul_zero] at exact_id
  have h := add_pos_of_pos_of_nonneg (mul_pos ax supportB)
    (mul_nonneg (sub_nonneg.mpr ordered) (le_of_lt support0))
  linarith only [h,exact_id]

theorem distinct_rays {a b : ℂ} (ax : 0<a.re) (bx : 0<b.re)
    (supportsA : ∃u,0<dot u a ∧ 0<dot u (a-b))
    (supportsB : ∃v,0<dot v b ∧ 0<dot v (b-a)) : det a b≠0 := by
  rcases le_total a.re b.re with ha|hb
  · obtain ⟨u,h0,hh⟩ := supportsA
    exact no_ray ax ha h0 hh
  · obtain ⟨v,h0,hh⟩ := supportsB
    have e : det b a = -det a b := by unfold det; ring
    intro h
    apply no_ray bx hb h0 hh
    rw [e,h,neg_zero]

theorem ray_order {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re)
    (order : a.im/a.re < b.im/b.re) : 0<det a b := by
  have t := (div_lt_div_iff₀ ha hb).mp order
  unfold det
  nlinarith only [t]

/-- The middle site of three strictly slope-ordered rays cannot be inside the
triangle formed by the origin and the other two sites when it has a strict
supporting line. The identity below clears all barycentric denominators. -/
theorem ordered_triple {a b c s : ℂ} (left : 0<det a b) (right : 0<det b c)
    (support0 : 0<dot s b) (supportA : 0<dot s (b-a)) (supportC : 0<dot s (b-c)) :
    0 < det (b-a) (c-a) := by
  have h : det (b-a) (c-a)*dot s b =
      det b c*dot s (b-a)+det a b*dot s (b-c) := by
    simp only [det,dot,Complex.sub_re,Complex.sub_im]
    ring
  have pos := add_pos (mul_pos right supportA) (mul_pos left supportC)
  by_contra! bad
  have neg := mul_nonpos_of_nonpos_of_nonneg bad (le_of_lt support0)
  linarith only [h,neg,pos]

private theorem shorter_component {a b : ℝ} (ha : 0<a) (hab : a≤b) : (b-a)^2<b^2 := by
  have h : 0<2*b-a := by linarith
  nlinarith only [mul_pos ha h]

private theorem higher_site {D : ℝ} {c d : ℂ} (cx : 0<c.re) (cx' : c.re<D)
    (cy : 0<c.im) (h : c.im≤d.im) (left : sq d≤D^2) (right : sq (d-(⟨D,0⟩:ℂ))≤D^2) :
    sq (d-c)<D^2 := by
  have yy := shorter_component cy h
  rcases le_total c.re d.re with le|ge
  · have xx := shorter_component cx le
    simp only [sq,Complex.sub_re,Complex.sub_im] at left ⊢
    nlinarith only [xx,yy,left]
  · have xx := shorter_component (sub_pos.mpr cx') (show D-c.re≤D-d.re by linarith)
    simp only [sq,Complex.sub_re,Complex.sub_im] at right ⊢
    nlinarith only [xx,yy,right]

/-- Two sites strictly above the diameter axis cannot themselves form a
diameter. This argument uses only rectangular-coordinate comparisons. -/
theorem same_half_shorter {D : ℝ} {c d : ℂ}
    (cx : 0<c.re) (cx' : c.re<D) (dx : 0<d.re) (dx' : d.re<D)
    (cy : 0<c.im) (dy : 0<d.im)
    (c0 : sq c≤D^2) (c1 : sq (c-(⟨D,0⟩:ℂ))≤D^2)
    (d0 : sq d≤D^2) (d1 : sq (d-(⟨D,0⟩:ℂ))≤D^2) : sq (d-c)<D^2 := by
  rcases le_total c.im d.im with h|h
  · exact higher_site cx cx' cy h d0 d1
  · have dist := higher_site dx dx' dy h c0 c1
    have swap : sq (d-c)=sq (c-d) := by
      simp only [sq,Complex.sub_re,Complex.sub_im]
      ring
    simpa only [swap] using dist

end Erdos132.DiameterFrame
#print axioms Erdos132.DiameterFrame.coordinates_sq
#print axioms Erdos132.DiameterFrame.coordinates_det
#print axioms Erdos132.DiameterFrame.horizontal_pos
#print axioms Erdos132.DiameterFrame.horizontal_lt
#print axioms Erdos132.DiameterFrame.strictly_supported
#print axioms Erdos132.DiameterFrame.distinct_rays
#print axioms Erdos132.DiameterFrame.ordered_triple
#print axioms Erdos132.DiameterFrame.same_half_shorter
