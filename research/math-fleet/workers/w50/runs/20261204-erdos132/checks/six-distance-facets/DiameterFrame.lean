import CircleChordProgressions

namespace Erdos132.DiameterFrame

open Erdos132.CircleChordProgressions renaming sq → chordNormSq, sq_pos → chordNormSq_pos

def dot (u v : ℂ) : ℝ := u.re*v.re + u.im*v.im
def det (u v : ℂ) : ℝ := u.re*v.im - u.im*v.re

def coordinates (o v p : ℂ) : ℂ := ⟨dot (p-o) v, det v (p-o)⟩

theorem coordinates_sq (o v p q : ℂ) :
    chordNormSq (coordinates o v p-coordinates o v q)=chordNormSq v*chordNormSq (p-q) := by
  simp only [coordinates,dot,det,chordNormSq,Complex.sub_re,Complex.sub_im]
  ring

theorem coordinates_det (o v a b c : ℂ) :
    det (coordinates o v b-coordinates o v a) (coordinates o v c-coordinates o v a)=
      chordNormSq v*det (b-a) (c-a) := by
  simp only [coordinates,dot,det,chordNormSq,Complex.sub_re,Complex.sub_im]
  ring

theorem coordinates_origin (o v : ℂ) : coordinates o v o=0 := by
  apply Complex.ext <;> simp [coordinates,dot,det]

theorem coordinates_other (a b : ℂ) : coordinates a (b-a) b=⟨chordNormSq (b-a),0⟩ := by
  apply Complex.ext <;> simp [coordinates,dot,det,chordNormSq] <;> ring

theorem horizontal_pos {a b p : ℂ} (other : p≠a) (bound : chordNormSq (p-b)≤chordNormSq (b-a)) :
    0 < (coordinates a (b-a) p).re := by
  have h : 2*(coordinates a (b-a) p).re=chordNormSq (p-a)+chordNormSq (b-a)-chordNormSq (p-b) := by
    simp only [coordinates,dot,chordNormSq,Complex.sub_re,Complex.sub_im]
    ring
  linarith only [h,bound,chordNormSq_pos (sub_ne_zero.mpr other)]

theorem horizontal_lt {a b p : ℂ} (other : p≠b) (bound : chordNormSq (p-a)≤chordNormSq (b-a)) :
    (coordinates a (b-a) p).re < chordNormSq (b-a) := by
  have h : 2*(chordNormSq (b-a)-(coordinates a (b-a) p).re)=chordNormSq (p-b)+chordNormSq (b-a)-chordNormSq (p-a) := by
    simp only [coordinates,dot,chordNormSq,Complex.sub_re,Complex.sub_im]
    ring
  linarith only [h,bound,chordNormSq_pos (sub_ne_zero.mpr other)]

/-- A farthest point b from z has a strictly supporting real linear form
on every different point w of the same closed disk. -/
theorem strictly_supported {z b w : ℂ} (ne : b≠w) (bound : chordNormSq (w-z)≤chordNormSq (b-z)) :
    0 < dot (b-z) (b-w) := by
  have h : 2*dot (b-z) (b-w)=chordNormSq (b-z)-chordNormSq (w-z)+chordNormSq (b-w) := by
    simp only [dot,chordNormSq,Complex.sub_re,Complex.sub_im]
    ring
  linarith only [h,bound,chordNormSq_pos (sub_ne_zero.mpr ne)]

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
    (cy : 0<c.im) (h : c.im≤d.im) (left : chordNormSq d≤D^2) (right : chordNormSq (d-(⟨D,0⟩:ℂ))≤D^2) :
    chordNormSq (d-c)<D^2 := by
  have yy := shorter_component cy h
  rcases le_total c.re d.re with le|ge
  · have xx := shorter_component cx le
    simp only [chordNormSq,Complex.sub_re,Complex.sub_im] at left ⊢
    nlinarith only [xx,yy,left]
  · have xx := shorter_component (sub_pos.mpr cx') (show D-c.re≤D-d.re by linarith)
    simp only [chordNormSq,Complex.sub_re,Complex.sub_im] at right ⊢
    nlinarith only [xx,yy,right]

/-- Two sites strictly above the diameter axis cannot themselves form a
diameter. This argument uses only rectangular-coordinate comparisons. -/
theorem same_half_shorter {D : ℝ} {c d : ℂ}
    (cx : 0<c.re) (cx' : c.re<D) (dx : 0<d.re) (dx' : d.re<D)
    (cy : 0<c.im) (dy : 0<d.im)
    (c0 : chordNormSq c≤D^2) (c1 : chordNormSq (c-(⟨D,0⟩:ℂ))≤D^2)
    (d0 : chordNormSq d≤D^2) (d1 : chordNormSq (d-(⟨D,0⟩:ℂ))≤D^2) : chordNormSq (d-c)<D^2 := by
  rcases le_total c.im d.im with h|h
  · exact higher_site cx cx' cy h d0 d1
  · have dist := higher_site dx dx' dy h c0 c1
    have swap : chordNormSq (d-c)=chordNormSq (c-d) := by
      simp only [chordNormSq,Complex.sub_re,Complex.sub_im]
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
