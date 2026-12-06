import W863UnivariateSamples
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.Filter.Finite

/-! # Leading-coefficient sign vectors on the two unbounded intervals

For fixed real univariate input polynomials the positive tail is determined
by their leading coefficients. Reflecting the variable gives the negative
tail, with the same convention for constant and zero polynomials. -/

namespace W863SampleTails

open Filter Polynomial Set W863UnivariateSamples
open scoped Polynomial

variable {ι : Type*}

noncomputable def positiveTail (P : ι → ℝ[X]) : ι → SignType :=
  fun i => SignType.sign (P i).leadingCoeff

noncomputable def reflected (P : ι → ℝ[X]) : ι → ℝ[X] :=
  fun i => (P i).comp (-X)

noncomputable def negativeTail (P : ι → ℝ[X]) : ι → SignType :=
  positiveTail (reflected P)

private theorem scalar_atTop (p : ℝ[X]) :
    ∀ᶠ t in atTop, SignType.sign (p.eval t) = SignType.sign p.leadingCoeff := by
  by_cases hp : 0 < p.degree
  · have nz := Polynomial.leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt hp)
    rcases lt_or_gt_of_ne nz with neg | pos
    · have near : ∀ᶠ t in atTop, p.eval t < 0 :=
        p.tendsto_atBot_of_leadingCoeff_nonpos hp neg.le (eventually_lt_atBot 0)
      exact near.mono fun _ ht => (sign_neg ht).trans (sign_neg neg).symm
    · have near : ∀ᶠ t in atTop, 0 < p.eval t :=
        p.tendsto_atTop_of_leadingCoeff_nonneg hp pos.le (eventually_gt_atTop 0)
      exact near.mono fun _ ht => (sign_pos ht).trans (sign_pos pos).symm
  · have constant : p = C (p.coeff 0) := eq_C_of_degree_le_zero (le_of_not_gt hp)
    exact Eventually.of_forall fun t => by rw [constant, eval_C, leadingCoeff_C]

theorem eventual_positive [Finite ι] (P : ι → ℝ[X]) :
    ∀ᶠ t in atTop, signs P t = positiveTail P := by
  have all : ∀ᶠ t in atTop, ∀ i, SignType.sign ((P i).eval t) = SignType.sign (P i).leadingCoeff :=
    Filter.eventually_all.mpr fun i => scalar_atTop (P i)
  exact all.mono fun _ h => funext h

theorem signs_reflected (P : ι → ℝ[X]) (t : ℝ) : signs (reflected P) t = signs P (-t) := by
  funext i
  simp only [signs, reflected, eval_comp, eval_neg, eval_X]

theorem eventual_negative [Finite ι] (P : ι → ℝ[X]) :
    ∀ᶠ t in atTop, signs P (-t) = negativeTail P := by
  simpa only [signs_reflected, negativeTail] using eventual_positive (reflected P)

/-- At both explicit sample points beyond all real roots the sign vector
already equals the respective leading-coefficient vector. -/
theorem tail_values [Fintype ι] (P : ι → ℝ[X]) :
    let r := radius (realRoots (activeProduct P))
    signs P r = positiveTail P ∧ signs P (-r) = negativeTail P := by
  let s := realRoots (activeProduct P)
  let r := radius s
  obtain ⟨z, hz, pos, neg⟩ := ((eventually_ge_atTop r).and
    ((eventual_positive P).and (eventual_negative P))).exists
  have hp : signs P r = signs P z := by
    apply signs_eq_on_interval
    intro t ht root
    rw [uIcc_of_le hz] at ht
    exact (not_lt_of_ge ht.1) (inside_radius s root).2
  have hn : signs P (-r) = signs P (-z) := by
    apply signs_eq_on_interval
    intro t ht root
    rw [uIcc_of_ge (neg_le_neg hz)] at ht
    exact (not_lt_of_ge ht.2) (inside_radius s root).1
  exact ⟨hp.trans pos, hn.trans neg⟩

/-- Existence of a real scalar is equivalent to testing two coefficient
sign vectors and checking the real roots of the active product or its
derivative. The conclusion contains no root-dependent cutoff. -/
theorem exists_iff_tails_or_roots [Fintype ι] (P : ι → ℝ[X]) (accept : (ι → SignType) → Prop) :
    (∃ x : ℝ, accept (signs P x)) ↔
      accept (positiveTail P) ∨ accept (negativeTail P) ∨
        ∃ x ∈ realRoots (activeProduct P) ∪ realRoots (activeProduct P).derivative,
          accept (signs P x) := by
  classical
  obtain ⟨pos, neg⟩ := tail_values P
  constructor
  · intro h
    obtain ⟨x, sample, hx⟩ := (exists_iff_samples P accept).mp h
    rcases Finset.mem_union.mp sample with old | rest
    · exact Or.inr (Or.inr ⟨x, Finset.mem_union_left _ old, hx⟩)
    rcases Finset.mem_union.mp rest with crit | tails
    · exact Or.inr (Or.inr ⟨x, Finset.mem_union_right _ crit, hx⟩)
    rcases Finset.mem_insert.mp tails with eqn | tip
    · rw [eqn, neg] at hx
      exact Or.inr (Or.inl hx)
    · rw [Finset.mem_singleton.mp tip, pos] at hx
      exact Or.inl hx
  · rintro (hp | hn | ⟨x, _, hx⟩)
    · exact ⟨_, pos.symm ▸ hp⟩
    · exact ⟨_, neg.symm ▸ hn⟩
    · exact ⟨x, hx⟩

end W863SampleTails
