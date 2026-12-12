import FormalConjectures.ErdosProblems.«661»

namespace Fleet661ScopedSwitchBudget

/-- Norm equality gives the factorized coordinate comparison. -/
theorem normFactors (x y u v : ℤ) (h : x^2+y^2=u^2+v^2) :
    (x-u)*(x+u)=(v-y)*(v+y) := by
  nlinarith

/-- Shared diagonal coordinate plus norm equality leaves only reflection. -/
theorem equalSumNorm (x y u v : ℝ) (hs : x+y=u+v)
    (hn : x^2+y^2=u^2+v^2) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have h : (x-u)*(x-v)=0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

/-- Multiplicative switch budget from two nonzero coordinate capacities. -/
theorem switchProduct (a b s r vx vy : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hx : a ≤ vx) (hy : b ≤ vy)
    (hux : vx ≤ r*s) (huy : vy ≤ r*s) :
    a*b*s ≤ r^2*s^3 := by
  have h : a*b ≤ (r*s)*(r*s) :=
    mul_le_mul (hx.trans hux) (hy.trans huy) hb (mul_nonneg hr hs)
  calc
    a*b*s ≤ (r*s)*(r*s)*s := mul_le_mul_of_nonneg_right h hs
    _ = r^2*s^3 := by ring

/-- Numerical Plotkin step, after weighted unordered-pair summation. -/
theorem plotkinStep (f W η : ℝ) (hf : 0 < f) (hW : 0 < W)
    (hη : 0 < η)
    (h : f*(f-1)/2*((1/2+η)*W) ≤ f^2*W/4) :
    f ≤ (1+2*η)/(2*η) := by
  have hh : f*W*(2*η*f-(1+2*η)) ≤ 0 := by nlinarith
  have hp : 0 < f*W := mul_pos hf hW
  have hq : 2*η*f-(1+2*η) ≤ 0 := by
    by_contra! hq
    have hpos := mul_pos hp hq
    linarith
  apply (le_div_iff₀ (by positivity : 0 < 2*η)).2
  linarith

end Fleet661ScopedSwitchBudget
