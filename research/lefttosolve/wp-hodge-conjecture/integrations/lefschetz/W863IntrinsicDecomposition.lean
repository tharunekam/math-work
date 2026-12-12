import W863IntrinsicLinearity

/-! Finite intrinsic period decomposition. Conditional on actual compatible
closed pure-character representatives, with no Hodge comparison asserted. -/
namespace W863IntrinsicDecomposition

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863LocalChartForms
open W863IntrinsicPeriod W863IntrinsicLinearity W863ChartTracePeriods
open scoped ContDiff BigOperators

variable {n d j : ℕ} {X : Set (HSpace n)} {ι : Type*}

theorem extends_zero :
    Extends (0 : Data d X → AmbientForm (HChartSpace d) j)
      (0 : AmbientForm (HSpace n) j) := by
  intro c p hp
  ext v
  simp

theorem extends_sum (I : Finset ι)
    (β : ι → Data d X → AmbientForm (HChartSpace d) j)
    (A : ι → AmbientForm (HSpace n) j) (h : ∀ i, Extends (β i) (A i)) :
    Extends (∑ i ∈ I, β i) (∑ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (extends_zero (n := n) (d := d) (j := j) (X := X))
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact extends_add (h i) ih

theorem period_sum (I : Finset ι) (A : ι → AmbientForm (HSpace n) j)
    (h : ∀ i, ContDiff ℝ 1 (A i)) (s : Chain j (HSpace n))
    (hs : IsSmoothChain s) :
    period (∑ i ∈ I, A i) s = ∑ i ∈ I, period (A i) s := by
  classical
  have hsum : ∀ J : Finset ι, ContDiff ℝ 1 (∑ i ∈ J, A i) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiff_const
    | insert i J hi ih =>
      rw [Finset.sum_insert hi]
      exact (h i).add ih
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : (0 : ℂ) • (0 : AmbientForm (HSpace n) j) = 0 := by
      funext x
      ext v
      change (0 : ℂ) • ((0 : AmbientForm (HSpace n) j) x v) = (0 : ℂ)
      exact zero_smul ℂ _
    simpa only [hz, zero_mul] using
      (period_smul (0 : ℂ) (0 : AmbientForm (HSpace n) j) s hs)
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      period_add _ _ (h i) (hsum I) s hs, ih]

/-- Any ambient extension of a finite sum has the sum of intrinsic periods. -/
theorem intrinsic_sum (hX : SmoothProj n d X) (I : Finset ι)
    (β : ι → Data d X → AmbientForm (HChartSpace d) j)
    (A : ι → AmbientForm (HSpace n) j)
    (hA : ∀ i, Extends (β i) (A i)) (sm : ∀ i, ContDiff ℝ 1 (A i))
    {form : AmbientForm (HSpace n) j} (hf : Extends (∑ i ∈ I, β i) form)
    (s : Chain j (HSpace n)) (inside : ChainIn X s) (smooth : IsSmoothChain s) :
    period form s = ∑ i ∈ I, period (A i) s :=
  (period_eq_of_chart hX (same_trace hf (extends_sum I β A hA)) s inside smooth).trans
    (period_sum I A sm s smooth)

variable {k : ℕ}

/-- Registered off-diagonal annihilation kills any extension of a finite
sum of compatible smooth closed pure off-diagonal chart families. -/
theorem annihilates_off_diagonal_sum (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (I : Finset ι) (a b : ι → ℕ)
    (β : ι → Data d X → AmbientForm (HChartSpace d) (2*k))
    (hs : ∀ i c, ContDiffOn ℝ ∞ (β i c) c.U) (hc : ∀ i, Compatible (β i))
    (degree : ∀ i, a i + b i = 2*k) (off : ∀ i, a i ≠ b i)
    (closed : ∀ i (c : Data d X) p, p ∈ c.U → extDeriv (β i c) p = 0)
    (weighted : ∀ i (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β i c p (fun t => z • v t) = (z^(a i) * (star z)^(b i)) * β i c p v)
    (s : Chain (2*k) (HSpace n)) (inside : ChainIn X s) (smooth : IsSmoothChain s)
    (vanish : ∀ form : AmbientForm (HSpace n) (2*k),
      OffDiagonalTest X d k form → period form s = 0)
    {form : AmbientForm (HSpace n) (2*k)}
    (hf : Extends (∑ i ∈ I, β i) form) : period form s = 0 := by
  classical
  choose A hA hExt using (fun i => extend_compatible hX hclosed (β i) (hs i) (hc i))
  have hE : ∀ i, Extends (β i) (A i) := hExt
  rw [intrinsic_sum hX I β A hE (fun i => contDiff_infty.mp (hA i) 1) hf s inside smooth]
  apply Finset.sum_eq_zero
  intro i hi
  exact annihilates_extension hX hclosed (β i) (hs i) (hc i)
    (degree i) (off i) (closed i) (weighted i) s inside smooth vanish (hE i)

end W863IntrinsicDecomposition
