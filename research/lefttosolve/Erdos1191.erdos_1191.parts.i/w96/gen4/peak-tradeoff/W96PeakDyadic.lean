import W96PeakQuad

/-! # All consecutive dyadic shells after a dense Sidon prefix

The simultaneous finite gap bound is based on connoranderson's translated
interval estimate in PR 18715 and the shifted-window method of O'Bryant.
The Hardy inequality below keeps its terminal term and the sharp constant.
-/

namespace W96PeakDyadic

open Finset W96PeakBudget W96PeakQuad

def energy (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2*energy f k+f (k+1)^2

theorem energy_eq_sum (f : ℕ → ℕ) (K : ℕ) :
    energy f K = ∑ i ∈ range K, 2^(K-(i+1))*f (i+1)^2 := by
  induction K with
  | zero => simp [energy]
  | succ k ih =>
    rw [energy, ih, mul_sum, sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    apply congrArg (·+f (k+1)^2)
    apply sum_congr rfl
    intro i hi
    have exponent : (k+1)-(i+1)=(k-(i+1))+1 := by
      have := mem_range.mp hi
      omega
    rw [exponent,pow_succ]
    ring

/-- The error in the rational induction step is the square (7x−17y)². -/
theorem hardy_rational {b Δ : ℕ → ℕ} (zero : b 0=0)
    (step : ∀ k, b (k+1)=b k+Δ (k+1)) (K : ℕ) :
    35*energy b K+84*b K^2 ≤ 408*energy Δ K := by
  have square (x y : ℕ) : 119*(x+y)^2 ≤ 168*x^2+408*y^2 := by
    have realBound : 119*((x:ℝ)+y)^2 ≤ 168*(x:ℝ)^2+408*(y:ℝ)^2 := by
      nlinarith only [sq_nonneg (7*(x:ℝ)-17*y)]
    exact_mod_cast realBound
  induction K with
  | zero => simp [energy, zero]
  | succ k ih =>
    simp only [energy, step]
    nlinarith only [ih,square (b k) (Δ (k+1))]

/-- The sharp square-sum Hardy bound for dyadic counts, with its terminal
remainder. After charging annulus widths, the coefficient is 3+2√2. -/
theorem hardy_sharp {b Δ : ℕ → ℕ} (zero : b 0=0)
    (step : ∀ k, b (k+1)=b k+Δ (k+1)) (K : ℕ) :
    (energy b K : ℝ)+(1+Real.sqrt 2)*(b K:ℝ)^2 ≤
      (6+4*Real.sqrt 2)*(energy Δ K:ℝ) := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have convex (x y : ℝ) :
      (2+s)*(x+y)^2 ≤ 2*(1+s)*x^2+(6+4*s)*y^2 := by
    have id : 2*(1+s)*x^2+(6+4*s)*y^2-(2+s)*(x+y)^2 =
        s*(x-(1+s)*y)^2 := by
      linear_combination (2*x*y-(s+2)*y^2)*hs
    linarith only [id, mul_nonneg nonneg (sq_nonneg (x-(1+s)*y))]
  change (energy b K:ℝ)+(1+s)*(b K:ℝ)^2 ≤ (6+4*s)*(energy Δ K:ℝ)
  induction K with
  | zero => simp [energy, zero]
  | succ k ih =>
    simp only [energy, step, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    nlinarith only [ih,convex (b k) (Δ (k+1))]

def marks (S : Finset ℕ) (j k : ℕ) := count S (2^(j+k))

def delta (S : Finset ℕ) (j k : ℕ) := marks S j k-marks S j (k-1)

private theorem marks_step (S : Finset ℕ) (j k : ℕ) : marks S j k ≤ marks S j (k+1) := by
  apply count_mono
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem telescope (S : Finset ℕ) (j K : ℕ) :
    (∑ i ∈ range K, delta S j (i+1))+marks S j 0=marks S j K := by
  induction K with
  | zero => simp
  | succ k ih =>
    have last : delta S j (k+1)=marks S j (k+1)-marks S j k := by
      simp only [delta,Nat.add_one_sub_one]
    rw [sum_range_succ,last]
    have one := marks_step S j k
    omega

private theorem choose_bound (h : ℕ) : 2*h.choose 2 ≤ h^2 := by
  cases h with
  | zero => decide
  | succ k =>
    have he := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.choose_one_right, Nat.add_one_sub_one] at he
    nlinarith [Nat.zero_le k]

/-- Exact simultaneous charge: the first shell has width 2^j, and every
succeeding shell has half the size of its upper endpoint. Thus the full
dyadic increment energy enters with coefficient two. -/
theorem all_shells_capacity {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    (j K h : ℕ) (hh : 0<h) :
    h^2*(2^K*marks S j 0^2+2*energy (delta S j) K) ≤
      (2^K*(2^j+h))*(h*marks S j K+h^2) := by
  let w : ℕ → ℕ
    | 0 => 2^K
    | k+1 => 2^(K-k)
  have bound (i : ℕ) (hi : i ∈ range (K+1)) :
      w i*(dyadicCut j (i+1)-dyadicCut j i+h-1) ≤ 2^K*(2^j+h) := by
    cases i with
    | zero =>
      apply Nat.mul_le_mul_left
      change 2^(j+0)-0+h-1 ≤ 2^j+h
      simp
    | succ k =>
      have maximum : k<K := by have := mem_range.mp hi; omega
      have power : 2^(K-k)*2^k=(2:ℕ)^K := by rw [←pow_add,Nat.sub_add_cancel maximum.le]
      have wt : 2^(K-k)≤(2:ℕ)^K := Nat.pow_le_pow_right (by decide) (Nat.sub_le K k)
      have width : dyadicCut j (k+1+1)-dyadicCut j (k+1)+h-1 ≤ 2^j*2^k+h := by
        change 2^(j+(k+1))-2^(j+k)+h-1 ≤ 2^j*2^k+h
        rw [←pow_add,Nat.add_succ,pow_succ]
        omega
      calc
        _ ≤ 2^(K-k)*(2^j*2^k+h) := Nat.mul_le_mul_left _ width
        _ = 2^j*(2^(K-k)*2^k)+2^(K-k)*h := by ring
        _ ≤ 2^j*2^K+2^K*h := Nat.add_le_add (by rw [power]) (Nat.mul_le_mul_right h wt)
        _ = _ := by ring
  let g (i : ℕ) := count S (dyadicCut j (i+1))-count S (dyadicCut j i)
  have first : g 0=marks S j 0 := by simp [g,dyadicCut,count_zero pos,marks]
  have later (i : ℕ) : g (i+1)=delta S j (i+1) := by
    simp only [g,dyadicCut,delta,marks,Nat.add_one_sub_one]
  have total : (∑ i ∈ range (K+1), g i)=marks S j K := by
    rw [sum_range_succ',first]
    simpa only [later] using telescope S j K
  have weighted : (∑ i ∈ range (K+1), w i*(h*g i)^2)=
      h^2*(2^K*marks S j 0^2+2*energy (delta S j) K) := by
    rw [sum_range_succ',first,energy_eq_sum]
    change (∑ i ∈ range K, 2^(K-i)*(h*g (i+1))^2)+2^K*(h*marks S j 0)^2=_
    have inner : (∑ i ∈ range K, 2^(K-i)*(h*g (i+1))^2)=
        (2*h^2)*(∑ i ∈ range K, 2^(K-(i+1))*delta S j (i+1)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have e : K-i=K-(i+1)+1 := by have := mem_range.mp hi; omega
      rw [e,pow_succ,later]
      ring
    rw [inner]
    ring
  have cap := dyadic_population_budget S sid (range (K+1)) j w h (2^K*(2^j+h)) hh bound
  change (∑ i ∈ range (K+1), w i*(h*g i)^2) ≤
    2^K*(2^j+h)*(h*(∑ i ∈ range (K+1), g i)+2*h.choose 2) at cap
  rw [weighted,total] at cap
  exact cap.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (choose_bound h) _))


def excess (S : Finset ℕ) (j k : ℕ) := marks S j k-marks S j 0

private theorem excess_step (S : Finset ℕ) (j k : ℕ) :
    excess S j (k+1)=excess S j k+delta S j (k+1) := by
  have one := marks_step S j k
  have first : marks S j 0 ≤ marks S j k := by
    apply count_mono
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [excess,delta,Nat.add_one_sub_one]
  omega

/-- A fully integral finite prefix and cumulative square-sum certificate. -/
theorem cumulative_rational {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    (j K h : ℕ) (hh : 0<h) :
    h^2*(35*energy (excess S j) K+204*2^K*marks S j 0^2) ≤
      204*2^K*(2^j+h)*(h*marks S j K+h^2) := by
  have hard := hardy_rational (show excess S j 0=0 by simp [excess]) (excess_step S j) K
  have lower : 35*energy (excess S j) K ≤ 408*energy (delta S j) K := by omega
  have cap := all_shells_capacity sid pos j K h hh
  nlinarith only [Nat.mul_le_mul_left (h^2) lower, Nat.mul_le_mul_left 204 cap]

/-- Sharp finite joint energy inequality. Dividing by h² 2^(j+K) gives
the prefix occupancy together with the cumulative square sum at all
dyadic scales in the finite horizon, including its exact terminal error. -/
theorem cumulative_sharp {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    (j K h : ℕ) (hh : 0<h) :
    (h:ℝ)^2*((energy (excess S j) K:ℝ)+(3+2*Real.sqrt 2)*(2:ℝ)^K*(marks S j 0:ℝ)^2) ≤
      (3+2*Real.sqrt 2)*(2:ℝ)^K*((2:ℝ)^j+h)*((h:ℝ)*marks S j K+(h:ℝ)^2) := by
  let P : ℝ := 3+2*Real.sqrt 2
  have hp : 0≤P := by dsimp [P]; positivity
  have hard := hardy_sharp (show excess S j 0=0 by simp [excess]) (excess_step S j) K
  have rem := mul_nonneg (show (0:ℝ) ≤ 1+Real.sqrt 2 by positivity)
    (sq_nonneg (excess S j K:ℝ))
  have lower : (energy (excess S j) K:ℝ) ≤ 2*P*(energy (delta S j) K:ℝ) := by
    dsimp [P]
    nlinarith only [hard,rem]
  have cap : (h:ℝ)^2*((2:ℝ)^K*(marks S j 0:ℝ)^2+2*(energy (delta S j) K:ℝ))
      ≤ (2:ℝ)^K*((2:ℝ)^j+h)*((h:ℝ)*marks S j K+(h:ℝ)^2) := by
    exact_mod_cast all_shells_capacity sid pos j K h hh
  change (h:ℝ)^2*((energy (excess S j) K:ℝ)+P*(2:ℝ)^K*(marks S j 0:ℝ)^2) ≤
    P*(2:ℝ)^K*((2:ℝ)^j+h)*((h:ℝ)*marks S j K+(h:ℝ)^2)
  nlinarith only [mul_le_mul_of_nonneg_left lower (sq_nonneg (h:ℝ)),
    mul_le_mul_of_nonneg_left cap hp]

end W96PeakDyadic
