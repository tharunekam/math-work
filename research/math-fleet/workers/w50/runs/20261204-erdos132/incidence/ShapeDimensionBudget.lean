import Mathlib.Tactic

namespace Erdos132.ShapeDimensionBudget

/-- Growth of a two-anchor field tower. The indices record the number of
retained points, shape rank, number of one-coordinate extensions, and
the number of squared distances already seen. -/
inductive Tower : ℕ → ℕ → ℕ → ℕ → Prop
  | anchors : Tower 2 0 0 1
  | two {j d b D D' : ℕ} (previous : Tower j d b D)
      (fresh : D+j ≤ D') : Tower (j+1) (d+2) b D'
  | one {j d b D D' : ℕ} (previous : Tower j d b D)
      (fresh : 2*D+j ≤ 2*D') : Tower (j+1) (d+1) (b+1) D'

theorem Tower.sites {j d b D : ℕ} (h : Tower j d b D) :
    2*j = d+b+4 := by
  induction h with
  | anchors => decide
  | two prev fresh ih => omega
  | one prev fresh ih => omega

/-- Each one-parameter step adds enough distances for the extra square
of the total number of those steps, in any order. -/
theorem Tower.potential {j d b D : ℕ} (h : Tower j d b D) :
    (d+3)^2+b^2 ≤ 8*D+1 := by
  induction h with
  | anchors => decide
  | two prev fresh ih =>
    have sites := prev.sites
    nlinarith
  | one prev fresh ih =>
    have sites := prev.sites
    nlinarith

private theorem odd_budget_int (a b D : ℤ) (parity : b=1 ∨ 3≤b)
    (genericCore : (a+2)*(a+1)+2*b*(a+1) ≤ 2*D)
    (tower : (2*a+b+3)^2+b^2 ≤ 8*D+1) :
    (2*a+b)^2+8*(2*a+b)+7 ≤ 8*D := by
  rcases parity with single | three
  · subst b
    nlinarith
  · by_cases small : 3*b+1 ≤ 2*(2*a+b)
    · have slack := mul_nonneg (show (0:ℤ)≤b-1 by omega)
          (show (0:ℤ)≤2*(2*a+b)-3*b-1 by omega)
      nlinarith
    · have slack := mul_nonneg (show (0:ℤ)≤b by omega)
          (show (0:ℤ)≤b-3 by omega)
      nlinarith

/-- Exact odd-rank lower bound in the absence of division. A greedy tower
starts with a maximally generic core of a+2 points and then has b single
extensions; each of those produces at least a+1 new distances into the core. -/
theorem odd_rank {a b r D : ℕ} (rank : 2*a+b=2*r+1)
    (genericCore : (a+2)*(a+1)+2*b*(a+1) ≤ 2*D)
    (tower : (2*a+b+3)^2+b^2 ≤ 8*D+1) :
    (r+2)*(r+3) ≤ 2*(D+1) := by
  have parityNat : b=1 ∨ 3≤b := by omega
  have parityInt : (b:ℤ)=1 ∨ 3≤(b:ℤ) := by exact_mod_cast parityNat
  have core' : ((a:ℤ)+2)*(a+1)+2*(b:ℤ)*(a+1) ≤ 2*(D:ℤ) := by
    exact_mod_cast genericCore
  have tower' : (2*(a:ℤ)+(b:ℤ)+3)^2+(b:ℤ)^2 ≤ 8*(D:ℤ)+1 := by
    exact_mod_cast tower
  have poly := odd_budget_int (a:ℤ) (b:ℤ) (D:ℤ) parityInt core' tower'
  have poly' : (2*a+b)^2+8*(2*a+b)+7 ≤ 8*D := by exact_mod_cast poly
  rw [rank] at poly'
  nlinarith

/-- Exact even-rank lower bound. Generic normalized coordinates achieve it. -/
theorem even_rank {j r b D : ℕ} (tower : Tower j (2*r) b D) :
    (r+1)*(r+2) ≤ 2*D := by
  have h := tower.potential
  nlinarith [Nat.zero_le (b^2)]

/-- Both lower bounds are attained algebraically at the claimed palette
sizes. The geometric coordinates are described in the companion proof. -/
theorem equality_arithmetic (r : ℕ) :
    (2*r+3)^2=4*((r+1)*(r+2))+1 ∧
    (2*r+1)^2+8*(2*r+1)+7+8=4*((r+2)*(r+3)) := by
  constructor <;> ring

end Erdos132.ShapeDimensionBudget

#print axioms Erdos132.ShapeDimensionBudget.Tower.potential
#print axioms Erdos132.ShapeDimensionBudget.even_rank
#print axioms Erdos132.ShapeDimensionBudget.odd_rank
#print axioms Erdos132.ShapeDimensionBudget.equality_arithmetic
