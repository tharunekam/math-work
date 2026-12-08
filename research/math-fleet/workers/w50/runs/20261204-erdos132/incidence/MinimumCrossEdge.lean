import Mathlib
namespace Erdos132.MinimumCrossEdge

theorem triangle_dichotomy (r s : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (h1 : r ≤ s+1) (h2 : s ≤ r+1)
    (hgap : r=s ∨ 2*r≤s ∨ 2*s≤r) :
    r=s ∨ (r=1 ∧ s=2) ∨ (r=2 ∧ s=1) := by
  rcases hgap with h | h | h
  · exact Or.inl h
  · right; left; constructor <;> linarith
  · right; right; constructor <;> linarith

theorem equidistant_axis (x y : ℝ)
    (h : (x+1/2)^2+y^2=(x-1/2)^2+y^2) : x=0 := by nlinarith

theorem extrapolate_left (x y : ℝ)
    (h1 : (x+1/2)^2+y^2=1) (h2 : (x-1/2)^2+y^2=4) :
    x= -(3/2) ∧ y=0 := by
  have hx : x= -(3/2) := by nlinarith
  refine ⟨hx, ?_⟩
  rw [hx] at h1
  nlinarith

theorem extrapolate_right (x y : ℝ)
    (h1 : (x+1/2)^2+y^2=4) (h2 : (x-1/2)^2+y^2=1) :
    x=3/2 ∧ y=0 := by
  have hx : x=3/2 := by nlinarith
  refine ⟨hx, ?_⟩
  rw [hx] at h1
  nlinarith

theorem affine_square (x t r : ℝ) :
    (x+r*t)^2-(1-r)*x^2-r*(x+t)^2=r*(r-1)*t^2 := by ring

theorem affine_rational_ratio (x t : ℝ) (r a b c : ℚ)
    (hx : x^2=(a:ℝ)) (h1 : (x+t)^2=(b:ℝ))
    (h2 : (x+(r:ℝ)*t)^2=(c:ℝ))
    (hr0 : r≠0) (hr1 : r≠1) (ht : t≠0) :
    ∃ q : ℚ, x=(q:ℝ)*t := by
  have hR0 : (r:ℝ)≠0 := by exact_mod_cast hr0
  have hR1' : (r:ℝ)≠1 := by exact_mod_cast hr1
  have hR1 : (r:ℝ)-1≠0 := sub_ne_zero.mpr hR1'
  let v : ℚ := (c-(1-r)*a-r*b)/(r*(r-1))
  have hV : (v:ℝ)=t^2 := by
    dsimp [v]
    push_cast
    apply (div_eq_iff (mul_ne_zero hR0 hR1)).2
    calc
      (c:ℝ)-(1-(r:ℝ))*(a:ℝ)-(r:ℝ)*(b:ℝ) =
          (x+(r:ℝ)*t)^2-(1-(r:ℝ))*x^2-(r:ℝ)*(x+t)^2 := by rw [hx,h1,h2]
      _ = t^2*((r:ℝ)*((r:ℝ)-1)) := by ring
  have he : (b:ℝ)-(a:ℝ)-t^2=2*x*t := by nlinarith only [hx,h1]
  refine ⟨(b-a-v)/(2*v), ?_⟩
  push_cast
  rw [hV,he]
  field_simp [ht]
  <;> ring

theorem rational_product (x y : ℝ) (a b c : ℚ)
    (hx : x^2=(a:ℝ)) (hy : y^2=(b:ℝ)) (hxy : (x-y)^2=(c:ℝ)) :
    ∃ q : ℚ, x*y=(q:ℝ) := by
  refine ⟨(a+b-c)/2, ?_⟩
  push_cast
  nlinarith only [hx,hy,hxy]

theorem pell_even_odd (u : ℤ) (X : ℕ → ℤ) (h0 : X 0=1)
    (hrec : ∀ k, X (k+2)=2*u*X (k+1)-X k) :
    ∀ k, ∃ t : ℤ, X (2*k)=2*t+1 := by
  intro k
  induction k with
  | zero => exact ⟨0, by simpa using h0⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨u*X (2*k+1)-t-1, ?_⟩
    have hi : 2*(k+1)=2*k+2 := by omega
    rw [hi,hrec,ht]
    ring

theorem pell_odd_factor (u : ℤ) (X : ℕ → ℤ) (h1 : X 1=u)
    (hrec : ∀ k, X (k+2)=2*u*X (k+1)-X k) :
    ∀ k, ∃ t : ℤ, X (2*k+1)=u*(2*t+1) := by
  intro k
  induction k with
  | zero => exact ⟨0, by simpa using h1⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨X (2*k+2)-t-1, ?_⟩
    have hi : 2*(k+1)+1=(2*k+1)+2 := by omega
    rw [hi,hrec,ht]
    have hj : 2*k+1+1=2*k+2 := by omega
    rw [hj]
    ring

theorem rhombus_trace (x y h : ℝ) (hh : h^2=3/4) :
    ((x+3/2)^2+y^2)+((x-3/2)^2+y^2)-
      (x^2+(y+h)^2)-(x^2+(y-h)^2)=3 := by nlinarith

theorem rhombus_radius_four_impossible (x y h : ℝ) (hh : h^2=3/4)
    (ha : (x+3/2)^2+y^2=4) (hb : (x-3/2)^2+y^2=4)
    (hc : x^2+(y+h)^2=1) (hd : x^2+(y-h)^2=4) : False := by
  have hx : x=0 := by nlinarith
  have hy : y^2=7/4 := by rw [hx] at ha; nlinarith
  have hp : y*h= -(3/4) := by nlinarith
  have hs : (y*h)^2=(21/16:ℝ) := by rw [mul_pow,hy,hh]; norm_num
  rw [hp] at hs
  norm_num at hs

theorem rhombus_radius_one (x y h : ℝ) (hh : h^2=3/4)
    (ha : (x+3/2)^2+y^2=4) (hb : (x-3/2)^2+y^2=1)
    (hc : x^2+(y+h)^2=1) (hd : x^2+(y-h)^2=1) :
    x=1/2 ∧ y=0 := by
  have hx : x=1/2 := by nlinarith
  have hp : y*h=0 := by nlinarith
  have hne : h≠0 := by intro hz; rw [hz] at hh; norm_num at hh
  exact ⟨hx,(mul_eq_zero.mp hp).resolve_right hne⟩

theorem three_fiber_bound (a b c n : ℕ)
    (hn : n=a+b+c) (ha : a≤3) (hb : b≤9) (hc : c≤9) : n≤21 := by omega

theorem three_fiber_no_extrapolate (a b c n : ℕ)
    (hn : n=a+b+c) (ha : a≤2) (hb : b≤9) (hc : c≤9) : n≤20 := by omega

end Erdos132.MinimumCrossEdge
#print axioms Erdos132.MinimumCrossEdge.triangle_dichotomy
#print axioms Erdos132.MinimumCrossEdge.equidistant_axis
#print axioms Erdos132.MinimumCrossEdge.extrapolate_left
#print axioms Erdos132.MinimumCrossEdge.extrapolate_right
#print axioms Erdos132.MinimumCrossEdge.affine_square
#print axioms Erdos132.MinimumCrossEdge.affine_rational_ratio
#print axioms Erdos132.MinimumCrossEdge.rational_product
#print axioms Erdos132.MinimumCrossEdge.pell_even_odd
#print axioms Erdos132.MinimumCrossEdge.pell_odd_factor
#print axioms Erdos132.MinimumCrossEdge.rhombus_trace
#print axioms Erdos132.MinimumCrossEdge.rhombus_radius_four_impossible
#print axioms Erdos132.MinimumCrossEdge.rhombus_radius_one
#print axioms Erdos132.MinimumCrossEdge.three_fiber_bound
#print axioms Erdos132.MinimumCrossEdge.three_fiber_no_extrapolate
