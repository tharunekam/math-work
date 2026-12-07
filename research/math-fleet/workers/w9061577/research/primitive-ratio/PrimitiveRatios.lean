import Mathlib

namespace W9061577.PrimitiveRatios

def poly (x : ℝ) : ℝ := x^3-x

private theorem monotone_on {x y : ℝ} (hx : 1≤x) (hxy : x≤y) : poly x ≤ poly y := by
  have hy : 1≤y := hx.trans hxy
  have factor : 0≤y^2+y*x+x^2-1 := by
    nlinarith [sq_nonneg y,sq_nonneg x,mul_nonneg (by linarith : 0≤y-1) (by linarith : 0≤x-1)]
  unfold poly
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) factor]

theorem magnitude_order {x y w N : ℝ} (hx : 2≤x) (hxy : x≤y) (hw : 1≤w)
    (hN : 2*|N|<x) (eq : poly x+poly y-poly w=N) : y<w ∧ w<x+y := by
  have x0 : 0≤x := by linarith
  have y0 : 0≤y := by linarith
  have hx2 : 4≤x^2 := by nlinarith [mul_nonneg (by linarith : 0≤x-2) (by linarith : 0≤x+2)]
  have fx : |N|<poly x := by
    unfold poly
    nlinarith [mul_nonneg x0 (by linarith : 0≤x^2-4)]
  constructor
  · by_contra! h
    have h₁ := monotone_on hw h
    linarith [le_abs_self N]
  · by_contra! h
    have h₁ := monotone_on (x:=x+y) (by linarith) h
    have h₂ : x≤x*y := by nlinarith [mul_nonneg x0 (by linarith : 0≤y-1)]
    have h₃ : x*y≤x*y*(x+y) := by nlinarith [mul_nonneg (mul_nonneg x0 y0) (by linarith : 0≤x+y-1)]
    unfold poly at h₁ eq
    nlinarith [neg_abs_le N]

theorem is_convergent {q : ℚ} (u v g a N : ℝ) (hu : 1≤u) (huv : u≤v)
    (hg : 0<g) (hden : (q.den:ℝ)≤g) (hlarge : 2≤g*u) (hw : 1≤g*(q:ℝ))
    (hN : 2*|N|<g*u) (ha : 0≤a) (cube : a^3=u^3+v^3)
    (eq : poly (g*u)+poly (g*v)-poly (g*(q:ℝ))=N) :
    ∃ n : ℕ, q = a.convergent n := by
  let r : ℝ := q
  have hg0 : 0≤g := hg.le
  have hguv : g*u≤g*v := mul_le_mul_of_nonneg_left huv hg0
  obtain ⟨h₁,h₂⟩ := magnitude_order hlarge hguv hw hN eq
  have hvr : v≤r := by
    by_contra! h
    have hh := mul_pos hg (sub_pos.mpr h)
    change g*v<g*r at h₁
    nlinarith
  have hru : r≤u+v := by
    by_contra! h
    have hh := mul_pos hg (sub_pos.mpr h)
    change g*r<g*u+g*v at h₂
    nlinarith
  have hva : v≤a := by
    by_contra! h
    have vv : 0<v := by linarith
    have uu : 0<u := by linarith
    have diff : 0<v-a := sub_pos.mpr h
    have hd : 0<(v-a)*(v^2+v*a+a^2) := by positivity
    nlinarith [show 0<u^3 by positivity]
  let C := r^2+r*a+a^2
  have hv : 1≤v := hu.trans huv
  have hsq (t:ℝ) (ht:v≤t) : v≤t^2 := by
    nlinarith [mul_nonneg (by linarith : 0≤t) (by linarith : 0≤t-1)]
  have hmix : v≤r*a := by nlinarith [mul_nonneg (by linarith : 0≤r) (by linarith : 0≤a-1)]
  have hC : 3*v≤C := by dsimp [C]; linarith [hsq r hvr,hsq a hva]
  have c0 : 0≤C := by linarith
  have ident : g^3*(r^3-a^3)=g*(r-u-v)-N := by
    change poly (g*u)+poly (g*v)-poly (g*r)=N at eq
    unfold poly at eq
    rw [cube]
    linear_combination -eq
  have hab : |r-a| *g^3*C ≤ g*u+|N| := by
    calc
      _ = |g^3*(r^3-a^3)| := by
        have hf : r^3-a^3=(r-a)*C := by dsimp [C]; ring
        rw [hf,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤g^3),abs_of_nonneg c0]
        ring
      _ = |g*(r-u-v)-N| := congrArg abs ident
      _ ≤ |g*(r-u-v)|+|N| := abs_sub _ _
      _ = g*(u+v-r)+|N| := by
        rw [abs_mul,abs_of_nonneg hg0,abs_of_nonpos (by linarith : r-u-v≤0)]
        ring
      _ ≤ _ := by nlinarith [mul_nonneg hg0 (sub_nonneg.mpr hvr)]
  have hcoef : 2*(g*u+|N|)<g*C := by
    nlinarith [mul_nonneg hg0 (by linarith : 0≤C-3*v)]
  have hhalf : |r-a| *g^2 < 1/2 := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_right h (mul_nonneg hg0 c0)
    nlinarith
  have den0 : 0<(q.den:ℝ) := by exact_mod_cast q.den_pos
  have hs : (q.den:ℝ)^2≤g^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hden) (show 0≤g+(q.den:ℝ) by positivity)]
  apply Real.exists_rat_eq_convergent
  rw [lt_div_iff₀ (by positivity),abs_sub_comm]
  change |r-a| *(2*(q.den:ℝ)^2)<1
  nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (r-a))]

end W9061577.PrimitiveRatios
