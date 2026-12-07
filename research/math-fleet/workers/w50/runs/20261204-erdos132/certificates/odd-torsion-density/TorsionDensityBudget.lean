import Mathlib

namespace Erdos132.TorsionDensityBudget

open scoped Classical BigOperators

/-- A budget for the old positive lengths that can be affected by nonunit
pairs, after grouping all ordinary rotation cosets by simultaneous conjugation. -/
theorem bank_count {g m R : ℕ} (pos : 1≤g)
    (bounds : m≤R+10*(g-1)+4*(g-1)*(g-2)) : m≤R+(g-1)*(4*g+2) := by
  cases g with
  | zero => omega
  | succ g =>
    cases g with
    | zero => simpa using bounds
    | succ k =>
      change m ≤ R+10*(k+1+1-1)+4*(k+1+1-1)*(k+1+1-2) at bounds
      change m ≤ R+(k+1+1-1)*(4*(k+1+1)+2)
      have a : k+1+1-1=k+1 := by omega
      have b : k+1+1-2=k := by omega
      rw [a,b] at bounds
      rw [a]
      nlinarith

/-- A lower bound on the number of occupied classes passes through the
Cauchy denominator, since the quotient increases at four or more old sites. -/
theorem restrict_classes {j g t Z : ℕ} (j4 : 4≤j) (t1 : 1≤t) (tg : t≤g)
    (energy : j^2*g≤Z*(2*j+8*(g-1))) :
    j^2*t≤Z*(2*j+8*(t-1)) := by
  have g1 : 1≤g := t1.trans tg
  have ga : g-1+1=g := by omega
  have ta : t-1+1=t := by omega
  have rearrange : (2*j+8*(g-1))*t≤(2*j+8*(t-1))*g := by
    have product := Nat.mul_le_mul_right (2*(j-4)) tg
    have jback : j-4+4=j := by omega
    nlinarith [congrArg (fun u : ℕ => u*t) ga,congrArg (fun u : ℕ => u*g) ta,
      congrArg (fun u : ℕ => u*t) jback,congrArg (fun u : ℕ => u*g) jback]
  have times : (j^2*t)*g≤(Z*(2*j+8*(t-1)))*g := calc
    _ = (j^2*g)*t := by ring
    _ ≤ (Z*(2*j+8*(g-1)))*t := Nat.mul_le_mul_right _ energy
    _ = Z*((2*j+8*(g-1))*t) := by ring
    _ ≤ Z*((2*j+8*(t-1))*g) := Nat.mul_le_mul_left _ rearrange
    _ = _ := by ring
  by_contra! bad
  have strict := Nat.mul_lt_mul_of_pos_right bad (by omega : 0<g)
  omega

theorem tested_threshold {j n m D R g target : ℕ} (j4 : 4≤j) (g1 : 1≤g)
    (t1 : 1≤target) (minimal : ∀ k,1≤k → m≤1+(k-1)*(4*k+2) → target≤k)
    (bank : m≤R+(g-1)*(4*g+2)) (frequency : D<R+n/2)
    (energy : j^2*g≤(D+1)*(2*j+8*(g-1)))
    (threshold : (n/2+1)*(2*j+8*(target-1))<j^2*target) : 2≤R := by
  by_contra! few
  have gt := minimal g g1 (by omega)
  have restricted := restrict_classes j4 t1 gt energy
  have z : D+1≤n/2+1 := by omega
  have bound := Nat.mul_le_mul_right (2*j+8*(target-1)) z
  omega

/-- Uniform old-chord survival. t is the ambient-to-marked population ratio.
The proof does not need an upper bound on the order of the ambient polygon. -/
theorem half_survival {j t g R old Z : ℝ} (jt : 1≤j) (tt : 1≤t)
    (gg : 1≤g) (rr : 0≤R) (spokes : j-1≤2*old)
    (angles : old≤R+(g-1)*(4*g+2))
    (energy : j^2*g≤Z*(2*j+8*(g-1))) (freq : 2*R<j-1 → 2*Z≤j*(t+1)) :
    j-1≤2*R+32*t^2 := by
  by_cases rich : j-1≤2*R
  · nlinarith [sq_nonneg t]
  have z := freq (by linarith)
  have t0 : 0≤t := by linarith
  have bigden : 0≤2*j+8*(g-1) := by linarith
  have scaled := mul_le_mul_of_nonneg_right z bigden
  have jd : j*(j*g)≤j*((t+1)*(j+4*(g-1))) := by nlinarith
  have reduce : j*g≤(t+1)*(j+4*(g-1)) := by
    by_contra! bad
    have p := mul_pos (by linarith : 0<j) (sub_pos.mpr bad)
    nlinarith
  by_cases large : 16*(t+1)≤j
  · have product := mul_nonneg (by linarith : 0≤j-16*(t+1)) (by linarith : 0≤g-1)
    have factor : j*(3*(g-1))≤j*(4*t) := by nlinarith
    have small : 3*(g-1)≤4*t := by
      by_contra! bad
      have p := mul_pos (by linarith : 0<j) (sub_pos.mpr bad)
      nlinarith
    have low := mul_nonneg (by linarith : 0≤4*t-3*(g-1)) (by linarith : 0≤4*t+3*(g-1))
    nlinarith [mul_nonneg t0 (by linarith : 0≤t-1),sq_nonneg (g-1)]
  · nlinarith [mul_nonneg t0 (by linarith : 0≤t-1)]

#print axioms bank_count
#print axioms restrict_classes
#print axioms tested_threshold
#print axioms half_survival

end Erdos132.TorsionDensityBudget
