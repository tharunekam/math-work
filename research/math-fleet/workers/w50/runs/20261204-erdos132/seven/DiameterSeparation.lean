module
public import PlanarGram
public import Mathlib.Tactic.Linarith

public section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram

/-- Projection onto a line of slope parameter k. -/
@[expose] noncomputable def projection (k : ℝ) (p : Plane) : ℝ := p 0 + k*p 1

private noncomputable def X (a b p : Plane) : ℝ :=
  (b 0-a 0)*(p 0-a 0) + (b 1-a 1)*(p 1-a 1)

private noncomputable def Y (a b p : Plane) : ℝ :=
  (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)

private theorem chart_metric (a b p q : Plane) :
    (X a b p-X a b q)^2 + (Y a b p-Y a b q)^2 = sqDist a b * sqDist p q := by
  simp only [X,Y,sqDist_coords]
  ring

private theorem chart_center (a b : Plane) :
    X a b a=0 ∧ Y a b a=0 ∧ X a b b=sqDist a b ∧ Y a b b=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [X,Y,sqDist_coords] <;> ring

private theorem chart_projection (k : ℝ) (a b p : Plane) :
    sqDist a b * (projection k p - projection k a) =
      (projection k b - projection k a)*X a b p +
      (k*(b 0-a 0)-(b 1-a 1))*Y a b p := by
  simp only [X,Y,sqDist_coords,projection]
  ring

private theorem interior_and_side {r x y g h t : ℝ} (hr : 0<r)
    (first : 0<x^2+y^2) (last : 0<(r-x)^2+y^2)
    (lo : x^2+y^2 ≤ r^2) (hi : (r-x)^2+y^2 ≤ r^2)
    (proj : r*t = g*x+h*y) (ht : 0<t) (hgt : g<t) :
    0<x ∧ x<r ∧ 0<h*y := by
  have px : 0<r*x := by nlinarith only [first,hi]
  have nx : 0<r*(r-x) := by nlinarith only [last,lo]
  have xpos := (mul_pos_iff_of_pos_left hr).mp px
  have xlt : x<r := by linarith [(mul_pos_iff_of_pos_left hr).mp nx]
  refine ⟨xpos,xlt,?_⟩
  rcases le_total g 0 with hg | hg
  · linarith only [mul_nonpos_of_nonpos_of_nonneg hg xpos.le,proj,mul_pos hr ht]
  · have bound := mul_nonneg hg (sub_nonneg.mpr xlt.le)
    have bigger := mul_pos hr (sub_pos.mpr hgt)
    nlinarith only [bound,bigger,proj]

private theorem convex_horizontal {r x s : ℝ} (hs : 0<s) (hR : s<r) :
    (x-s)^2 < x^2 ∨ (x-s)^2 < (r-x)^2 := by
  by_cases h : s ≤ x
  · left
    nlinarith only [mul_pos hs (show 0<2*x-s by linarith)]
  · right
    nlinarith only [mul_pos (sub_pos.mpr hR) (show 0<r+s-2*x by linarith)]

private theorem upper_lens {r x y s t : ℝ} (hs : 0<s) (hR : s<r) (ht : 0≤t) (hyt : t≤y)
    (lo : x^2+y^2 ≤ r^2) (hi : (r-x)^2+y^2 ≤ r^2) :
    (x-s)^2+(y-t)^2 < r^2 := by
  have hh : (y-t)^2 ≤ y^2 := by
    nlinarith only [mul_nonneg ht (show 0≤2*y-t by linarith)]
  rcases convex_horizontal (x:=x) hs hR with h|h <;> linarith

private theorem same_side {r x y s t : ℝ} (hx : 0<x) (hxr : x<r) (hs : 0<s) (hsr : s<r)
    (lo : x^2+y^2 ≤ r^2) (hi : (r-x)^2+y^2 ≤ r^2)
    (lo' : s^2+t^2 ≤ r^2) (hi' : (r-s)^2+t^2 ≤ r^2)
    (sign : 0≤y*t) : (x-s)^2+(y-t)^2 < r^2 := by
  have pos_case {Y T : ℝ} (hY : 0≤Y) (hT : 0≤T)
      (l : x^2+Y^2 ≤ r^2) (u : (r-x)^2+Y^2 ≤ r^2)
      (l' : s^2+T^2 ≤ r^2) (u' : (r-s)^2+T^2 ≤ r^2) :
      (x-s)^2+(Y-T)^2 < r^2 := by
    rcases le_total T Y with h|h
    · exact upper_lens hs hsr hT h l u
    · nlinarith only [upper_lens hx hxr hY h l' u']
  rcases (mul_nonneg_iff.mp sign) with ⟨hy,ht⟩|⟨hy,ht⟩
  · exact pos_case hy ht lo hi lo' hi'
  · have e := pos_case (neg_nonneg.mpr hy) (neg_nonneg.mpr ht)
      (by simpa only [even_two.neg_pow] using lo) (by simpa only [even_two.neg_pow] using hi)
      (by simpa only [even_two.neg_pow] using lo') (by simpa only [even_two.neg_pow] using hi')
    nlinarith only [e]

private theorem lens_bounds (a b p : Plane) (ab : a≠b) (ap : a≠p) (bp : b≠p)
    (da : sqDist a p ≤ sqDist a b) (db : sqDist b p ≤ sqDist a b) :
    let r := sqDist a b
    0<X a b p ∧ X a b p<r ∧ (X a b p)^2+(Y a b p)^2≤r^2 ∧
      (r-X a b p)^2+(Y a b p)^2≤r^2 := by
  dsimp only
  obtain ⟨x0,y0,x1,y1⟩ := chart_center a b
  have hr := sqDist_pos ab
  have m := chart_metric a b a p
  have n := chart_metric a b b p
  rw [x0,y0] at m
  rw [x1,y1] at n
  simp only [zero_sub,even_two.neg_pow] at m n
  have lo : (X a b p)^2+(Y a b p)^2≤(sqDist a b)^2 := by
    rw [m,pow_two]
    exact mul_le_mul_of_nonneg_left da hr.le
  have hi : (sqDist a b-X a b p)^2+(Y a b p)^2≤(sqDist a b)^2 := by
    rw [n,pow_two]
    exact mul_le_mul_of_nonneg_left db hr.le
  have fst : 0<(X a b p)^2+(Y a b p)^2 := by rw [m]; exact mul_pos hr (sqDist_pos ap)
  have snd : 0<(sqDist a b-X a b p)^2+(Y a b p)^2 := by rw [n]; exact mul_pos hr (sqDist_pos bp)
  have px : 0<sqDist a b*X a b p := by nlinarith only [fst,hi]
  have nx : 0<sqDist a b*(sqDist a b-X a b p) := by nlinarith only [snd,lo]
  exact ⟨(mul_pos_iff_of_pos_left hr).mp px,by linarith [(mul_pos_iff_of_pos_left hr).mp nx],lo,hi⟩

private theorem opposite_sides (a b c d : Plane) (ab : a≠b)
    (ac : a≠c) (bc : b≠c) (ad : a≠d) (bd : b≠d) (eq : sqDist c d=sqDist a b)
    (acD : sqDist a c≤sqDist a b) (bcD : sqDist b c≤sqDist a b)
    (adD : sqDist a d≤sqDist a b) (bdD : sqDist b d≤sqDist a b) :
    Y a b c * Y a b d < 0 := by
  by_contra! pos
  obtain ⟨cx,cX,cl,ch⟩ := lens_bounds a b c ab ac bc acD bcD
  obtain ⟨dx,dX,dl,dh⟩ := lens_bounds a b d ab ad bd adD bdD
  have h := same_side cx cX dx dX cl ch dl dh pos
  rw [chart_metric,eq,pow_two] at h
  exact (lt_irrefl _ h)

/-- Two distance-realizing pairs with all four cross distances bounded by the
first pair's distance cannot be strictly separated by a linear projection.
Squaring avoids square roots, and no general-position assumption is needed. -/
theorem separated_pair_shorter (k : ℝ) (a b c d : Plane) (ab : a≠b)
    (ac : projection k a < projection k c) (ad : projection k a < projection k d)
    (bc : projection k b < projection k c) (bd : projection k b < projection k d)
    (acD : sqDist a c ≤ sqDist a b) (adD : sqDist a d ≤ sqDist a b)
    (bcD : sqDist b c ≤ sqDist a b) (bdD : sqDist b d ≤ sqDist a b) :
    sqDist c d < sqDist a b := by
  let R := sqDist a b
  have hr : 0<R := sqDist_pos ab
  obtain ⟨x0,y0,x1,y1⟩ := chart_center a b
  have data (p : Plane) (ha : projection k a < projection k p) (hb : projection k b < projection k p)
      (da : sqDist a p ≤ R) (db : sqDist b p ≤ R) :
      0<X a b p ∧ X a b p<R ∧ 0<(k*(b 0-a 0)-(b 1-a 1))*Y a b p ∧
      (X a b p)^2+(Y a b p)^2 ≤ R^2 ∧ (R-X a b p)^2+(Y a b p)^2 ≤ R^2 := by
    have m := chart_metric a b a p
    have n := chart_metric a b b p
    rw [x0,y0] at m
    rw [x1,y1] at n
    simp only [zero_sub,even_two.neg_pow] at m n
    change (X a b p)^2 + (Y a b p)^2 = R * sqDist a p at m
    change (R-X a b p)^2 + (Y a b p)^2 = R * sqDist b p at n
    have hpa : 0 < sqDist a p := sqDist_pos (fun e => (ne_of_lt ha) (congrArg (projection k) e))
    have hpb : 0 < sqDist b p := sqDist_pos (fun e => (ne_of_lt hb) (congrArg (projection k) e))
    have lo : (X a b p)^2 + (Y a b p)^2 ≤ R^2 := by
      nlinarith only [m,mul_nonneg hr.le (sub_nonneg.mpr da)]
    have hi : (R-X a b p)^2 + (Y a b p)^2 ≤ R^2 := by
      nlinarith only [n,mul_nonneg hr.le (sub_nonneg.mpr db)]
    obtain ⟨p1,p2,p3⟩ := interior_and_side hr
      (by rw [m]; exact mul_pos hr hpa) (by rw [n]; exact mul_pos hr hpb) lo hi
      (chart_projection k a b p) (sub_pos.mpr ha) (sub_lt_sub_right hb _)
    exact ⟨p1,p2,p3,lo,hi⟩
  obtain ⟨cx,cX,cY,cl,ch⟩ := data c ac bc acD bcD
  obtain ⟨dx,dX,dY,dl,dh⟩ := data d ad bd adD bdD
  have sign : 0<Y a b c*Y a b d := by
    rcases (mul_pos_iff.mp cY) with ⟨hc,hy⟩|⟨hc,hy⟩ <;>
      rcases (mul_pos_iff.mp dY) with ⟨hd,hz⟩|⟨hd,hz⟩
    · exact mul_pos hy hz
    · linarith
    · linarith
    · exact mul_pos_of_neg_of_neg hy hz
  have bound := same_side cx cX dx dX cl ch dl dh sign.le
  rw [chart_metric] at bound
  change R * sqDist c d < R^2 at bound
  rw [pow_two] at bound
  exact (mul_lt_mul_iff_right₀ hr).mp bound

/-- No diameter edge can be disjoint from a triangle of diameter edges.
Each edge of the triangle would have its endpoints on opposite sides of
the line through the other diameter, which three vertices cannot satisfy. -/
theorem no_diameter_triangle_outside_edge (A : Finset Plane) (D : ℝ)
    (bound : ∀ x ∈ A, ∀ y ∈ A, sqDist x y ≤ D)
    (a b : Plane) (t : Fin 3 → Plane) (ha : a∈A) (hb : b∈A)
    (ht : ∀ i, t i∈A) (ab : a≠b) (ad : sqDist a b=D)
    (disja : ∀ i, a≠t i) (disjb : ∀ i, b≠t i)
    (tri : ∀ i j, i≠j → sqDist (t i) (t j)=D) : False := by
  have h (i j : Fin 3) (ne : i≠j) : Y a b (t i)*Y a b (t j)<0 := by
    apply opposite_sides a b (t i) (t j) ab (disja i) (disjb i) (disja j) (disjb j)
    · exact (tri i j ne).trans ad.symm
    all_goals rw [ad]; exact bound _ (by assumption) _ (ht _)
  have neg01 := h 0 1 (by decide)
  have neg12 := h 1 2 (by decide)
  have neg02 := h 0 2 (by decide)
  have pos := mul_pos_of_neg_of_neg neg01 neg12
  have nn := mul_nonpos_of_nonpos_of_nonneg neg02.le (sq_nonneg (Y a b (t 1)))
  nlinarith only [pos,nn]

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.separated_pair_shorter
#print axioms Erdos132.DiameterSeparation.no_diameter_triangle_outside_edge
