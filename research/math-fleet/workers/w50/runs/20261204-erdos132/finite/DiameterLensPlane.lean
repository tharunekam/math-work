import Mathlib.Tactic

namespace Erdos132.DiameterLensPlane

abbrev Point := ℝ × ℝ
def dot (p q : Point) : ℝ := p.1*q.1+p.2*q.2
def det (p q : Point) : ℝ := p.1*q.2-p.2*q.1
def normSq (p : Point) : ℝ := dot p p
def dSq (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

private theorem polar (u p : Point) : 2*dot u p=normSq u+normSq p-dSq u p := by
  simp only [dSq,normSq,dot]
  ring

private theorem lagrange (u p : Point) :
    (dot u p)^2+(det u p)^2 = normSq u*normSq p := by
  simp only [dot,det,normSq]
  ring

noncomputable def x (u p : Point) (s : ℝ) : ℝ := 2*dot u p/s
noncomputable def y (u p : Point) (s : ℝ) : ℝ := 2*det u p/s

/-- All coordinates use the common squared scale; choosing a square root of the scale
or fixing the sign of the orientation is unnecessary. -/
theorem horizontal {u p : Point} {s a b : ℝ} (hs : s≠0) (base : normSq u=9*s)
    (left : normSq p=s*a) (right : dSq u p=s*b) :
    x u p s=9+a-b := by
  unfold x
  rw [polar,base,left,right]
  field_simp [hs]

theorem radial {u : Point} (p : Point) {s : ℝ} (hs : s≠0) (base : normSq u=9*s) :
    (x u p s)^2+(y u p s)^2=36*normSq p/s := by
  calc
    _ = 4*(dot u p^2+det u p^2)/s^2 := by
      unfold x y
      field_simp [hs]
      ring
    _ = _ := by
      rw [lagrange,base]
      field_simp [hs]
      ring

theorem height {u p : Point} {s a b : ℝ} (hs : s≠0) (base : normSq u=9*s)
    (left : normSq p=s*a) (right : dSq u p=s*b) :
    (y u p s)^2=36*a-(9+a-b)^2 := by
  have h := radial p hs base
  rw [horizontal hs base left right,left] at h
  have e : 36*(s*a)/s=36*a := by field_simp [hs]
  linarith [e]

private theorem gram_difference (u p q : Point) :
    (dot u p-dot u q)^2+(det u p-det u q)^2=normSq u*dSq p q := by
  simp only [dot,det,normSq,dSq]
  ring

theorem pair_distance {u : Point} (p q : Point) {s : ℝ}
    (hs : s≠0) (base : normSq u=9*s) :
    (x u p s-x u q s)^2+(y u p s-y u q s)^2=36*dSq p q/s := by
  calc
    _ = 4*((dot u p-dot u q)^2+(det u p-det u q)^2)/s^2 := by
      unfold x y
      field_simp [hs]
      ring
    _ = _ := by
      rw [gram_difference,base]
      field_simp [hs]
      ring

/-- The single squared equation and the sign of its unsquared side encode the
distance of the two points. -/
theorem signed_numerator {u p q : Point} {s d : ℝ} (hs : s≠0) (base : normSq u=9*s)
    (pair : dSq p q=s*d) :
    (x u p s-x u q s)^2+(y u p s)^2+(y u q s)^2-36*d =
      2*y u p s*y u q s := by
  have h := pair_distance p q hs base
  rw [pair] at h
  have e : 36*(s*d)/s=36*d := by field_simp [hs]
  rw [e] at h
  nlinarith only [h]

theorem squared_numerator {u p q : Point} {s d : ℝ} (hs : s≠0) (base : normSq u=9*s)
    (pair : dSq p q=s*d) :
    ((x u p s-x u q s)^2+(y u p s)^2+(y u q s)^2-36*d)^2 =
      4*(y u p s)^2*(y u q s)^2 := by
  rw [signed_numerator hs base pair]
  ring

theorem determined {u p q : Point} {s : ℝ} (hs : s≠0) (base : normSq u=9*s)
    (hx : x u p s=x u q s) (hy : y u p s=y u q s) : p=q := by
  have hz : 36*dSq p q/s=0 := by
    simpa [hx,hy] using (pair_distance p q hs base).symm
  have dist : dSq p q=0 := by
    have hm := (div_eq_iff hs).mp hz
    linarith
  unfold dSq at dist
  have h₁ : (p.1-q.1)^2=0 := by nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
  have h₂ : (p.2-q.2)^2=0 := by linarith
  have h₃ : p.1-q.1=0 := by simpa using h₁
  have h₄ : p.2-q.2=0 := by simpa using h₂
  exact Prod.ext (sub_eq_zero.mp h₃) (sub_eq_zero.mp h₄)

end Erdos132.DiameterLensPlane
#print axioms Erdos132.DiameterLensPlane.height
#print axioms Erdos132.DiameterLensPlane.squared_numerator
#print axioms Erdos132.DiameterLensPlane.determined
