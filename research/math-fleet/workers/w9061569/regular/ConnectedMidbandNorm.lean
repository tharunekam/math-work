import Mathlib

namespace Erdos552

/-- Exact order of the paired-fiber midband construction. -/
theorem connected_norm_midband_order (q : ℕ) :
    4*q*(16*q+1) = (8*q)^2+(8*q)/2 := by
  have h : (8*q)/2=4*q := by omega
  rw [h]
  ring

/-- An odd number of pairs in each of two odd factors gives half-dimension odd. -/
theorem connected_norm_pair_dimension (q p : ℕ) (hq : q%2=1) (hp : p%2=1) :
    (2*q*p)%4=2 := by
  obtain ⟨a,ha⟩ : ∃ a : ℕ, q=2*a+1 := ⟨q/2, by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : ℕ, p=2*b+1 := ⟨p/2, by omega⟩
  rw [ha,hb]
  have h : 2*(2*a+1)*(2*b+1)=4*(2*a*b+a+b)+2 := by ring
  rw [h]
  omega

/-- Quotient eigenvalue and square ledger. -/
theorem connected_norm_quotient_ledger (q z : ℤ) :
    let c := 3*q-z^2
    let e := z^2-q
    c+e=2*q ∧ 8*q-2*(c-e)=4*z^2 ∧
      2*(2*q)+c+e=6*q := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- An invertible quotient coefficient remains injective after nilpotent perturbation. -/
theorem connected_norm_nilpotent_injective {R : Type*} [CommRing R]
    (a b x v : R) (n : ℕ) (hab : a*b=1) (hx : x^n=0)
    (h : (a+x)*v=0) : v=0 := by
  have hv : v=(-b*x)*v := by
    calc
      v = (a*b)*v := by rw [hab,one_mul]
      _ = b*((a+x)*v)-b*x*v := by ring
      _ = (-b*x)*v := by rw [h]; ring
  have hk : ∀ k : ℕ, v=(-b*x)^k*v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        v = (-b*x)^k*v := ih
        _ = (-b*x)^k*((-b*x)*v) :=
          congrArg (fun t => (-b*x)^k*t) hv
        _ = (-b*x)^(k+1)*v := by rw [pow_succ]; ring
  have hnil : (-b*x)^n=0 := by rw [mul_pow,hx,mul_zero]
  calc
    v = (-b*x)^n*v := hk n
    _ = 0 := by rw [hnil,zero_mul]

/-- Equal row and column sums force a paired-fiber block to have contrast form. -/
theorem connected_norm_fiber_block (a b c e : ℚ)
    (hr : a+b=c+e) (hc : a+c=b+e) : a=e ∧ b=c := by
  constructor <;> linarith

/-- A spectral gap of d/3 is sufficient for the middle-size rounding penalty. -/
theorem connected_norm_cut_gap (d x : ℝ) (hd : 4≤d)
    (hx : 1/d≤x) (hx' : x≤1/2) : d/3*x*(1-x)≥1/4 := by
  have hdpos : 0<d := by linarith
  have hq : 1/d≤(1:ℝ)/4 := by
    apply (div_le_iff₀ hdpos).2
    linarith
  have hprod : 0≤(x-1/d)*(1-x-1/d) :=
    mul_nonneg (sub_nonneg.mpr hx) (by linarith)
  have hmon : (1/d)*(1-1/d)≤x*(1-x) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hmon (show 0≤d/3 by positivity)
  have hcalc : d/3*((1/d)*(1-1/d))=(1-1/d)/3 := by
    field_simp
  rw [hcalc] at hmul
  nlinarith

end Erdos552

#print axioms Erdos552.connected_norm_midband_order
#print axioms Erdos552.connected_norm_pair_dimension
#print axioms Erdos552.connected_norm_quotient_ledger
#print axioms Erdos552.connected_norm_nilpotent_injective
#print axioms Erdos552.connected_norm_fiber_block
#print axioms Erdos552.connected_norm_cut_gap
