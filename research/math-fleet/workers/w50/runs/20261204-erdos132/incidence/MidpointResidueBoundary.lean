import Mathlib

namespace W50.MidpointResidueBoundary

theorem four_power_difference (a b : ℕ) (hab : b ≤ a) :
    (4:ℤ)^a-4^b=((4:ℤ)^(a-b)-1)*(2:ℤ)^(2*b) := by
  have h₁ : (4:ℤ)^a=4^b*4^(a-b) := by
    rw [← pow_add]
    congr 1
    omega
  have h₂ : (2:ℤ)^(2*b)=4^b := by
    rw [pow_mul]
    norm_num
  rw [h₁,h₂]
  ring

theorem four_power_odd_unit (k : ℕ) (hk : k≠0) :
    (((4:ℤ)^k-1 : ℤ) : ZMod 2)=1 := by
  push_cast
  have h : (4:ZMod 2)=0 := by decide
  rw [h,zero_pow hk]
  decide

theorem strict_odd_power_distinct (u v : ℤ) (a b : ℕ)
    (hu : (u : ZMod 2)=1) (hab : a<b) :
    u*(2:ℤ)^a ≠ v*(2:ℤ)^b := by
  intro he
  have hpow : (2:ℤ)^b=2^a*2^(b-a) := by
    rw [← pow_add]
    congr 1
    omega
  have hh : (2:ℤ)^a*u=(2:ℤ)^a*(v*2^(b-a)) := by
    rw [hpow] at he
    linear_combination he
  have hcancel : u=v*2^(b-a) :=
    mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hh
  have hc := congrArg (fun z : ℤ => (z : ZMod 2)) hcancel
  push_cast at hc
  have htwo : (2:ZMod 2)=0 := by decide
  have hpos : b-a≠0 := by omega
  rw [hu,htwo,zero_pow hpos,mul_zero] at hc
  exact one_ne_zero hc

theorem odd_power_exponent_unique (u v : ℤ) (a b : ℕ)
    (hu : (u : ZMod 2)=1) (hv : (v : ZMod 2)=1)
    (he : u*(2:ℤ)^a = v*(2:ℤ)^b) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (strict_odd_power_distinct u v a b hu h he)
  · exact h
  · exact False.elim (strict_odd_power_distinct v u b a hv h he.symm)

-- Clear a common nonnegative power of four before applying this lemma
-- to a collection of signed powers in the physical configuration.
theorem no_double_of_power_difference (a b c d : ℕ) (hab : b<a) (hcd : d<c) :
    (4:ℤ)^a-4^b ≠ 2*((4:ℤ)^c-4^d) := by
  intro he
  rw [four_power_difference a b (Nat.le_of_lt hab),
      four_power_difference c d (Nat.le_of_lt hcd)] at he
  have hu := four_power_odd_unit (a-b) (by omega)
  have hv := four_power_odd_unit (c-d) (by omega)
  have he' : ((4:ℤ)^(a-b)-1)*2^(2*b)=
      ((4:ℤ)^(c-d)-1)*2^(2*d+1) := by
    rw [pow_succ]
    linear_combination he
  have h := odd_power_exponent_unique _ _ _ _ hu hv he'
  omega

theorem axis_bound (x y h z : ℝ)
    (hx : 0<x) (hx1 : x≤1) (hy : 0<y) (hy1 : y≤1)
    (hh : 3/4≤h) (hz : 3/4≤z)
    (h1 : 4*h^2+(x-y)^2=4) (h2 : 4*z^2+y^2=4) :
    |h-z| < x/2 := by
  have ht : 4*(h-z)*(h+z)=x*(2*y-x) := by nlinarith
  have hs : 0≤h+z := by linarith
  have hxz : 0≤x*(h+z-3/2) := mul_nonneg hx.le (by linarith)
  have hp : 0≤x*(2+2*y-x) := mul_nonneg hx.le (by linarith)
  have hq : 0≤x*(2-2*y+x) := mul_nonneg hx.le (by linarith)
  rw [abs_lt]
  constructor
  · by_contra hn
    push_neg at hn
    have hn' : 0≤(z-h-x/2)*(h+z) :=
      mul_nonneg (by linarith) hs
    nlinarith
  · by_contra hn
    push_neg at hn
    have hn' : 0≤(h-z-x/2)*(h+z) :=
      mul_nonneg (by linarith) hs
    nlinarith

theorem midpoint_rigidity (x y h t r : ℝ)
    (hx : 0<x) (hr0 : 0≤r) (ht : |t|<x/2)
    (hr : r^2=t^2+x^2/4)
    (hgap : x/2≤r → r<x → r=x/2)
    (hm : h^2+(x-y)^2/4=1)
    (hfar : (t-h)^2+y^2/4=1) :
    t=0 ∧ x=2*y := by
  have hb := abs_lt.mp ht
  have ht2 : t^2<x^2/4 := by
    have hh := mul_pos (show 0<x/2-t by linarith)
      (show 0<x/2+t by linarith)
    nlinarith
  have hrlo : x/2≤r := by
    by_contra hn
    push_neg at hn
    have hh := mul_pos (show 0<x/2-r by linarith)
      (show 0<x/2+r by linarith)
    nlinarith [sq_nonneg t]
  have hrhi : r<x := by
    by_contra hn
    push_neg at hn
    have hh := mul_nonneg (show 0≤r-x by linarith)
      (show 0≤r+x by linarith)
    nlinarith [sq_nonneg x]
  have hre := hgap hrlo hrhi
  have htzero : t=0 := by
    have hs : t^2=0 := by rw [hre] at hr; nlinarith
    have hs' : t*t=0 := by simpa [pow_two] using hs
    exact (mul_eq_zero.mp hs').elim id id
  subst t
  have hprod : x*(x-2*y)=0 := by nlinarith
  exact ⟨rfl, by
    have hsub := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hx)
    linarith⟩

theorem rational_height_forced (t y R : ℚ) (h : ℝ)
    (ht : t≠0)
    (he : (t:ℝ)^2+1-2*(t:ℝ)*h=(R:ℝ)*((t:ℝ)^2+(y:ℝ)^2)) :
    h = (((t^2+1-R*(t^2+y^2))/(2*t) : ℚ) : ℝ) := by
  push_cast
  have ht' : (t:ℝ)≠0 := by exact_mod_cast ht
  apply (eq_div_iff (mul_ne_zero (by norm_num) ht')).2
  nlinarith

end W50.MidpointResidueBoundary

#print axioms W50.MidpointResidueBoundary.four_power_difference
#print axioms W50.MidpointResidueBoundary.four_power_odd_unit
#print axioms W50.MidpointResidueBoundary.strict_odd_power_distinct
#print axioms W50.MidpointResidueBoundary.odd_power_exponent_unique
#print axioms W50.MidpointResidueBoundary.no_double_of_power_difference
#print axioms W50.MidpointResidueBoundary.axis_bound
#print axioms W50.MidpointResidueBoundary.midpoint_rigidity
#print axioms W50.MidpointResidueBoundary.rational_height_forced
