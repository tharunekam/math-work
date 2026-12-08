import TrueAmbientPowerAlternative

namespace E138Regularity.Higher
open Finset

private theorem nat_le_power_two_physical (n : ℕ) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : 0<2^n := by positivity
    rw [pow_succ]
    omega

/-- With L≥1 and d≥1 the explicit polynomial word length m=16d²L
already separates the physical tail from a quarter of the diagonal mass. -/
theorem true_ambient_polynomial_tail (d L : ℕ) (dp : 0<d) (lp : 0<L) :
    let m := 16*d^2*L
    ((1/8:ℝ)^m)^2≤(((m*L:ℕ):ℝ)⁻¹)^d/4 := by
  intro m
  let x := d*L
  have xp : 1≤x := Nat.mul_pos dp lp
  have w : m*L=16*x^2 := by dsimp only [m,x]; ring
  have x2 := Nat.pow_le_pow_left (nat_le_power_two_physical x) 2
  have freq : m*L≤2^(4+2*x) := calc
    _ = 16*x^2 := w
    _ ≤ 16*(2^x)^2 := Nat.mul_le_mul_left 16 x2
    _ = _ := by rw [pow_add,←pow_mul]; simp only [Nat.mul_comm x 2]; norm_num
  have base : 4+2*x≤6*x := by omega
  have scale := Nat.mul_le_mul_right d base
  have dpos : 1≤x*d := Nat.mul_pos xp dp
  have mx : m=16*(x*d) := by dsimp only [m,x]; ring
  have exp : 2+(4+2*x)*d≤(3*m)*2 := by rw [mx]; nlinarith only [scale,dpos]
  have bound : 4*(m*L)^d≤(8^m)^2 := calc
    _ ≤ 4*(2^(4+2*x))^d := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left freq d)
    _ = 2^(2+(4+2*x)*d) := by rw [pow_add,pow_mul]; norm_num
    _ ≤ 2^((3*m)*2) := Nat.pow_le_pow_right (by decide) exp
    _ = (8^m)^2 := by rw [pow_mul,pow_mul]; norm_num
  have wp : 0<((m*L:ℕ):ℝ) := by
    exact_mod_cast (show 0<m*L by dsimp only [m]; positivity)
  have realBound : 4*((m*L:ℕ):ℝ)^d≤((8:ℝ)^m)^2 := by exact_mod_cast bound
  have wpd := pow_pos wp d
  have ep : 0<((8:ℝ)^m)^2 := by positivity
  rw [one_div,inv_pow,inv_pow,inv_pow,inv_eq_one_div,inv_eq_one_div]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),div_mul_eq_mul_div,one_mul,div_le_div_iff₀ ep wpd]
  simpa only [one_mul] using realBound

/-- The quantitative physical alternative has no free analytic
small-tail hypothesis when the ambient word length is chosen explicitly. -/
theorem true_polynomial_power_hit_or_new_normal (d Q N s : ℕ)
    (dp : 0<d) (qp : 0<Q) (np : 0<N) (V : Set (Fin d → ℝ))
    (u : Fin d → ℝ) (inside : u ∈ V) :
    let L := 8*Q
    let m := 16*d^2*L
    (∃ n ∈ range N, ∀ i, |((n:ℝ)+1)^s*u i-(round (((n:ℝ)+1)^s*u i):ℝ)|<
      (2*(Q:ℝ))⁻¹) ∨
    ∃ k : Fin d → ℤ, (∀ i, |k i|≤(m*L:ℕ)) ∧
      (∃ y ∈ V, (∑ i, (k i:ℝ)*y i)≠0) ∧
      (((m*L:ℕ):ℝ)⁻¹)^d/2≤‖originalPositivePowerMean s N (∑ i,(k i:ℝ)*u i)‖ := by
  intro L m
  have lp : 0<L := Nat.mul_pos (by decide) qp
  have mp : 0<m := by dsimp only [m]; positivity
  exact true_ambient_power_hit_or_new_normal d m Q N s mp qp np V u inside
    (true_ambient_polynomial_tail d L dp lp)

end E138Regularity.Higher
