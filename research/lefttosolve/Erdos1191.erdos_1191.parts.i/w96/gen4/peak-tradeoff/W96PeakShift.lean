import Mathlib

/-! # Loss of autocorrelation under a shift with disjoint iterated support

For a compactly supported real window, one sufficiently large translate is
orthogonal to the original one. Telescoping gives an explicit saving in the
one-step autocorrelation. This is the Hilbert-space input to a natural-density
upper bound for small difference endpoints in Erdős 1194.
-/

namespace W96PeakShift

open scoped BigOperators RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A chain with constant upper bound for the distance between adjacent terms. -/
theorem chain_norm (v : ℕ → H) (D : ℝ)
    (step : ∀ i, ‖v i - v (i+1)‖ ≤ D) (m : ℕ) :
    ‖v 0 - v m‖ ≤ (m : ℝ)*D := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ ≤ ‖v 0 - v m‖ + ‖v m - v (m+1)‖ := norm_sub_le ..
      _ ≤ (m : ℝ)*D + D := add_le_add ih (step m)
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

/-- The one-step inner product loses at least one m-th squared fraction of
the energy if the m-th step is orthogonal. Clearing denominators keeps this
statement valid even in the zero-vector case. -/
theorem orthogonal_translate_bound (v : ℕ → H) (m : ℕ)
    (norms : ∀ i, ‖v i‖ = ‖v 0‖)
    (step : ∀ i, ‖v i - v (i+1)‖ ≤ ‖v 0 - v 1‖)
    (apart : ⟪v 0, v m⟫_ℝ=0) :
    (m : ℝ)^2 * ⟪v 0, v 1⟫_ℝ ≤ ((m : ℝ)^2-1)*‖v 0‖^2 := by
  have complete := norm_sub_sq_real (v 0) (v m)
  rw [apart,norms m] at complete
  have adjacent := norm_sub_sq_real (v 0) (v 1)
  rw [norms 1] at adjacent
  have squared := pow_le_pow_left₀ (norm_nonneg (v 0-v m)) (chain_norm v _ step m) 2
  nlinarith only [squared,complete,congrArg (fun z : ℝ => (m : ℝ)^2*z) adjacent]

/-- An explicit finite correlation estimate for any permutation of indices.
It applies to a shift on a sufficiently long finite cycle by padding the
window with zeros. The public hypothesis and conclusion are dot products. -/
theorem finite_permutation_bound {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (f : ι → ℝ) (m : ℕ) (separated : (∑ i, f i*f ((e^m) i))=0) :
    (m : ℝ)^2*(∑ i, f i*f (e i)) ≤ ((m : ℝ)^2-1)*(∑ i, (f i)^2) := by
  classical
  let v (j : ℕ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun x => f ((e^j) x))
  have norms (j : ℕ) : ‖v j‖=‖v 0‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    change (∑ x, ‖f ((e^j) x)‖^2)=∑ x, ‖f x‖^2
    exact (e^j).sum_comp (fun x => ‖f x‖^2)
  have step (j : ℕ) : ‖v j-v (j+1)‖ ≤ ‖v 0-v 1‖ := by
    apply le_of_eq
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    change (∑ x, ‖f ((e^j) x)-f ((e^(j+1)) x)‖^2)=∑ x, ‖f x-f (e x)‖^2
    rw [pow_succ' e j]
    exact (e^j).sum_comp (fun x => ‖f x-f (e x)‖^2)
  have dot (j k : ℕ) : ⟪v j,v k⟫_ℝ = ∑ x, f ((e^j) x)*f ((e^k) x) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro x _
    exact Real.inner_apply _ _
  have far : ⟪v 0,v m⟫_ℝ=0 := by simpa [dot] using separated
  have first : ⟪v 0,v 1⟫_ℝ=∑ x, f x*f (e x) := by simpa using dot 0 1
  have mass : ‖v 0‖^2=∑ x, (f x)^2 := by
    rw [←real_inner_self_eq_norm_sq,dot]
    simp [pow_two]
  simpa only [first,mass] using orthogonal_translate_bound v m norms step far

end W96PeakShift
