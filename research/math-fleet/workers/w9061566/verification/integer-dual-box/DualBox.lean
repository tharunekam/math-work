import Mathlib

/-! Integer dual certificates for finitely many equalities, upper rows, and boxes. -/

namespace Erdos28.DualBox

open scoped BigOperators

variable {V E U : Type*}

/-- A finite integer linear problem and the proposed integer dual multipliers.
The coefficients of upper rows are written in the direction `row ≤ upperRhs`. -/
structure Certificate (V E U : Type*) where
  vars : Finset V
  eqs : Finset E
  uppers : Finset U
  scale : ℤ
  obj : V → ℤ
  lo : V → ℤ
  hi : V → ℤ
  eqCoeff : E → V → ℤ
  eqRhs : E → ℤ
  eqMult : E → ℤ
  upperCoeff : U → V → ℤ
  upperRhs : U → ℤ
  upperMult : U → ℤ

namespace Certificate

variable (p : Certificate V E U)

def objective (x : V → ℤ) : ℤ := ∑ i ∈ p.vars, p.obj i * x i

def residual (i : V) : ℤ :=
  p.scale * p.obj i - (∑ j ∈ p.eqs, p.eqMult j * p.eqCoeff j i) -
    (∑ j ∈ p.uppers, p.upperMult j * p.upperCoeff j i)

def rhsPart : ℤ :=
  (∑ j ∈ p.eqs, p.eqMult j * p.eqRhs j) +
    (∑ j ∈ p.uppers, p.upperMult j * p.upperRhs j)

def boxPart : ℤ :=
  ∑ i ∈ p.vars, min (p.residual i * p.lo i) (p.residual i * p.hi i)

structure Feasible (x : V → ℤ) : Prop where
  boxes : ∀ i ∈ p.vars, p.lo i ≤ x i ∧ x i ≤ p.hi i
  equalities : ∀ j ∈ p.eqs, (∑ i ∈ p.vars, p.eqCoeff j i * x i) = p.eqRhs j
  inequalities : ∀ j ∈ p.uppers, (∑ i ∈ p.vars, p.upperCoeff j i * x i) ≤ p.upperRhs j

private theorem swap_weighted_sum {I J : Type*} (rows : Finset I) (vars : Finset J)
    (m : I → ℤ) (a : I → J → ℤ) (x : J → ℤ) :
    (∑ j ∈ rows, m j * (∑ i ∈ vars, a j i * x i)) =
      ∑ i ∈ vars, (∑ j ∈ rows, m j * a j i) * x i := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem box_term_le (r lo hi x : ℤ) (hl : lo ≤ x) (hu : x ≤ hi) :
    min (r * lo) (r * hi) ≤ r * x := by
  by_cases h : 0 ≤ r
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu (le_of_lt (lt_of_not_ge h)))

/-- Each upper-row multiplier is nonpositive. Equality multipliers may have either sign. -/
theorem lower_bound (x : V → ℤ) (hx : p.Feasible x)
    (hsign : ∀ j ∈ p.uppers, p.upperMult j ≤ 0) :
    p.rhsPart + p.boxPart ≤ p.scale * p.objective x := by
  classical
  let eqCol (i : V) := ∑ j ∈ p.eqs, p.eqMult j * p.eqCoeff j i
  let upCol (i : V) := ∑ j ∈ p.uppers, p.upperMult j * p.upperCoeff j i
  have heq : (∑ j ∈ p.eqs, p.eqMult j * p.eqRhs j) =
      ∑ i ∈ p.vars, eqCol i * x i := by
    calc
      _ = ∑ j ∈ p.eqs, p.eqMult j * (∑ i ∈ p.vars, p.eqCoeff j i * x i) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hx.equalities j hj]
      _ = _ := swap_weighted_sum p.eqs p.vars p.eqMult p.eqCoeff x
  have hup : (∑ j ∈ p.uppers, p.upperMult j * p.upperRhs j) ≤
      ∑ i ∈ p.vars, upCol i * x i := by
    calc
      _ ≤ ∑ j ∈ p.uppers, p.upperMult j * (∑ i ∈ p.vars, p.upperCoeff j i * x i) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonpos_left (hx.inequalities j hj) (hsign j hj)
      _ = _ := swap_weighted_sum p.uppers p.vars p.upperMult p.upperCoeff x
  have hb : p.boxPart ≤ ∑ i ∈ p.vars, p.residual i * x i := by
    exact Finset.sum_le_sum fun i hi =>
      box_term_le _ _ _ _ (hx.boxes i hi).1 (hx.boxes i hi).2
  calc
    p.rhsPart + p.boxPart ≤
        ((∑ i ∈ p.vars, eqCol i * x i) + (∑ i ∈ p.vars, upCol i * x i)) +
          (∑ i ∈ p.vars, p.residual i * x i) := add_le_add (add_le_add heq.le hup) hb
    _ = ∑ i ∈ p.vars, (eqCol i + upCol i + p.residual i) * x i := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ = ∑ i ∈ p.vars, p.scale * (p.obj i * x i) := by
      apply Finset.sum_congr rfl
      intro i _
      have h : eqCol i + upCol i + p.residual i = p.scale * p.obj i := by
        dsimp only [eqCol, upCol, residual]
        abel
      rw [h, mul_assoc]
    _ = p.scale * p.objective x := by
      simp only [objective, Finset.mul_sum]

/-- A strict dual gap excludes every feasible vector at the specified exact objective. -/
theorem excludes_value (value : ℤ) (hsign : ∀ j ∈ p.uppers, p.upperMult j ≤ 0)
    (gap : p.scale * value < p.rhsPart + p.boxPart)
    (x : V → ℤ) (hx : p.Feasible x) (hvalue : p.objective x = value) : False := by
  have h := p.lower_bound x hx hsign
  rw [hvalue] at h
  exact (not_lt_of_ge h) gap

end Certificate
end Erdos28.DualBox

#print axioms Erdos28.DualBox.Certificate.lower_bound
#print axioms Erdos28.DualBox.Certificate.excludes_value
