import Mathlib

/-! A diagonal bound for the Gram form of a rectangular real matrix gives a
harmonic bound on its row sums. The stronger statement permits any vector on
the other shore. All sums are unnormalized, and the shores may differ in size. -/

open scoped BigOperators

noncomputable section

namespace MathFleet.W58.HarmonicDegree

variable {X Y : Type*}

def forward [Fintype Y] (K : X → Y → ℝ) (u : Y → ℝ) (x : X) : ℝ :=
  ∑ y, K x y * u y

def backward [Fintype X] (K : X → Y → ℝ) (g : X → ℝ) (y : Y) : ℝ :=
  ∑ x, K x y * g x

def gram [Fintype Y] (K : X → Y → ℝ) (x z : X) : ℝ :=
  ∑ y, K x y * K z y

theorem pairing [Fintype X] [Fintype Y] (K : X → Y → ℝ) (u : Y → ℝ) (g : X → ℝ) :
    ∑ y, backward K g y * u y = ∑ x, forward K u x * g x := by
  simp only [backward, forward, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- If the transpose satisfies the stated diagonal quadratic envelope, the
forward operator takes the usual squared norm to the reciprocal-weighted
squared norm. The proof also works for zero diagonal entries, using Lean's
usual totalized division. -/
theorem harmonic_test [Fintype X] [Fintype Y] (K : X → Y → ℝ) (D : X → ℝ)
    (hK : ∀ g : X → ℝ, ∑ y, (backward K g y)^2 ≤ ∑ x, D x * (g x)^2)
    (u : Y → ℝ) : ∑ x, (forward K u x)^2 / D x ≤ ∑ y, (u y)^2 := by
  let g : X → ℝ := fun x => forward K u x / D x
  have hpair (x : X) : forward K u x * g x = (forward K u x)^2 / D x := by
    change forward K u x * (forward K u x / D x) = _
    rw [← mul_div_assoc, pow_two]
  have hdiag (x : X) : D x * (g x)^2 = forward K u x * g x := by
    by_cases hx : D x = 0
    · simp [g, hx]
    · have hcancel : g x * D x = forward K u x := div_mul_cancel₀ _ hx
      calc
        D x * (g x)^2 = (g x * D x) * g x := by ring
        _ = _ := by rw [hcancel]
  have henv := hK g
  simp_rw [hdiag] at henv
  have hs : (∑ y, (2 * (backward K g y * u y) - (backward K g y)^2)) ≤ ∑ y, (u y)^2 := by
    apply Finset.sum_le_sum
    intro y _
    nlinarith only [sq_nonneg (backward K g y - u y)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, pairing K u g] at hs
  calc
    _ = ∑ x, forward K u x * g x := Finset.sum_congr rfl (fun x _ => (hpair x).symm)
    _ ≤ _ := by linarith only [hs, henv]

/-- The harmonic sum of squared signed row sums is at most the size of the
opposite shore. This is the all-ones test in the stronger operator bound. -/
theorem harmonic_row_sum [Fintype X] [Fintype Y] (K : X → Y → ℝ) (D : X → ℝ)
    (hK : ∀ g : X → ℝ, ∑ y, (backward K g y)^2 ≤ ∑ x, D x * (g x)^2) :
    ∑ x, (∑ y, K x y)^2 / D x ≤ (Fintype.card Y : ℝ) := by
  simpa [forward] using harmonic_test K D hK (fun _ => 1)

private theorem twice_term (a u v : ℝ) :
    2 * (a*u*v) ≤ |a| * u^2 + |a| * v^2 := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
    nlinarith only [mul_nonneg ha (sq_nonneg (u-v))]
  · have hn : a < 0 := lt_of_not_ge ha
    rw [abs_of_neg hn]
    nlinarith only [mul_nonneg (neg_nonneg.mpr hn.le) (sq_nonneg (u+v))]

/-- The sums of the entrywise absolute values of a symmetric matrix's rows
give a diagonal upper bound on its quadratic form. -/
theorem symmetric_envelope [Fintype X] (C : X → X → ℝ)
    (hC : ∀ x z, C x z = C z x) (g : X → ℝ) :
    ∑ x, ∑ z, C x z * g x * g z ≤ ∑ x, (∑ z, |C x z|) * (g x)^2 := by
  have hrow : (∑ x, ∑ z, |C x z| * (g x)^2) = ∑ x, (∑ z, |C x z|) * (g x)^2 := by
    simp only [Finset.sum_mul]
  have hcol : (∑ x, ∑ z, |C x z| * (g z)^2) = ∑ x, (∑ z, |C x z|) * (g x)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [hC x z]
  have hh : (∑ x, ∑ z, 2 * (C x z * g x * g z)) ≤
      ∑ x, ∑ z, (|C x z| * (g x)^2 + |C x z| * (g z)^2) :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun z _ => twice_term _ _ _))
  have hleft : (∑ x, ∑ z, 2 * (C x z * g x * g z)) =
      2 * (∑ x, ∑ z, C x z * g x * g z) := by simp only [Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at hh
  rw [hleft, hrow, hcol] at hh
  linarith only [hh]

/-- The exact gap in the row-sum envelope of a symmetric kernel is its
Dirichlet energy. The sum on the left counts ordered pairs. -/
theorem symmetric_gap [Fintype X] (C : X → X → ℝ)
    (hC : ∀ x z, C x z = C z x) (g : X → ℝ) :
    (∑ x, ∑ z, C x z * (g x - g z)^2) =
      2 * ((∑ x, (∑ z, C x z) * (g x)^2) - (∑ x, ∑ z, C x z * g x * g z)) := by
  have hrow : (∑ x, ∑ z, C x z * (g x)^2) = ∑ x, (∑ z, C x z) * (g x)^2 := by
    simp only [Finset.sum_mul]
  have hcol : (∑ x, ∑ z, C x z * (g z)^2) = ∑ x, (∑ z, C x z) * (g x)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [hC x z]
  have hmixed : (∑ x, ∑ z, 2 * (C x z * g x * g z)) =
      2 * (∑ x, ∑ z, C x z * g x * g z) := by simp only [Finset.mul_sum]
  have expand (x z : X) :
      C x z * (g x - g z)^2 =
        (C x z * (g x)^2 + C x z * (g z)^2) - 2 * (C x z * g x * g z) := by ring
  simp_rw [expand]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hrow, hcol, hmixed]
  ring

/-- In an entrywise nonnegative symmetric kernel, attaining the row-sum
bound forces the vector to agree on each positive edge. -/
theorem eq_on_positive_of_envelope_eq [Fintype X] (C : X → X → ℝ)
    (hC : ∀ x z, C x z = C z x) (hn : ∀ x z, 0 ≤ C x z) (g : X → ℝ)
    (heq : (∑ x, ∑ z, C x z * g x * g z) = ∑ x, (∑ z, C x z) * (g x)^2)
    {x z : X} (hxz : 0 < C x z) : g x = g z := by
  have hgap := symmetric_gap C hC g
  rw [heq, sub_self, mul_zero] at hgap
  have hterm (i j : X) : 0 ≤ C i j * (g i - g j)^2 :=
    mul_nonneg (hn i j) (sq_nonneg _)
  have houter (i : X) : 0 ≤ ∑ j, C i j * (g i - g j)^2 :=
    Finset.sum_nonneg (fun j _ => hterm i j)
  have hr : (∑ j, C x j * (g x - g j)^2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => houter i)).mp hgap x (Finset.mem_univ x)
  have hz : C x z * (g x - g z)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm x j)).mp hr z (Finset.mem_univ z)
  have hprod : (g x - g z) * (g x - g z) = 0 := by
    simpa only [pow_two] using (mul_eq_zero.mp hz).resolve_left (ne_of_gt hxz)
  exact (mul_eq_zero.mp hprod).elim sub_eq_zero.mp sub_eq_zero.mp

theorem gram_form [Fintype X] [Fintype Y] (K : X → Y → ℝ) (g : X → ℝ) :
    ∑ y, (backward K g y)^2 = ∑ x, ∑ z, gram K x z * g x * g z := by
  calc
    _ = ∑ y, ∑ x, ∑ z, (K x y * g x) * (K z y * g z) := by
      apply Finset.sum_congr rfl
      intro y _
      change (∑ x, K x y * g x)^2 = _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ x, ∑ y, ∑ z, (K x y * g x) * (K z y * g z) := Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ y, (K x y * g x) * (K z y * g z) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      simp only [gram, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro y _
      ring

theorem gram_envelope [Fintype X] [Fintype Y] (K : X → Y → ℝ) (g : X → ℝ) :
    ∑ y, (backward K g y)^2 ≤ ∑ x, (∑ z, |gram K x z|) * (g x)^2 := by
  rw [gram_form]
  apply symmetric_envelope
  intro x z
  apply Finset.sum_congr rfl
  intro y _
  exact mul_comm _ _

theorem harmonic_gram_row_sum [Fintype X] [Fintype Y] (K : X → Y → ℝ) :
    (∑ x, (∑ y, K x y)^2 / (∑ z, |gram K x z|)) ≤ (Fintype.card Y : ℝ) :=
  harmonic_row_sum K _ (gram_envelope K)

#print axioms harmonic_test
#print axioms harmonic_row_sum
#print axioms symmetric_envelope
#print axioms symmetric_gap
#print axioms eq_on_positive_of_envelope_eq
#print axioms gram_envelope
#print axioms harmonic_gram_row_sum

end MathFleet.W58.HarmonicDegree
