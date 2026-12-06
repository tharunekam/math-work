import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Sign.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas

/-! A set with a finite sign presentation and empty interior satisfies a single
nonzero real polynomial equation. The variables may form an arbitrary type. -/
namespace W863ThinPolynomial

open Filter MvPolynomial Set
open scoped Topology

variable {σ ι : Type*}

/-- Near a point where a real polynomial is nonzero its sign is constant. -/
theorem sign_stable (p : MvPolynomial σ ℝ) (x : σ → ℝ) (h : eval x p ≠ 0) :
    ∀ᶠ y in 𝓝 x, SignType.sign (eval y p) = SignType.sign (eval x p) := by
  rcases lt_or_gt_of_ne h with neg | pos
  · have near : ∀ᶠ y in 𝓝 x, eval y p < 0 := p.continuous_eval.continuousAt (Iio_mem_nhds neg)
    exact near.mono fun _ hy => (sign_neg hy).trans (sign_neg neg).symm
  · have near : ∀ᶠ y in 𝓝 x, 0 < eval y p := p.continuous_eval.continuousAt (Ioi_mem_nhds pos)
    exact near.mono fun _ hy => (sign_pos hy).trans (sign_pos pos).symm

theorem relation_of_empty_interior [Fintype ι] (P : ι → MvPolynomial σ ℝ)
    (accept : (ι → SignType) → Prop) (s : Set (σ → ℝ))
    (description : ∀ x, x ∈ s ↔ accept (fun i => SignType.sign (eval x (P i))))
    (thin : interior s = ∅) : ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ s, eval x p = 0 := by
  classical
  let active := Finset.univ.filter fun i => P i ≠ 0
  refine ⟨active.prod P, Finset.prod_ne_zero_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2), ?_⟩
  intro x hx
  have factor : ∃ i ∈ active, eval x (P i) = 0 := by
    by_contra hf
    have stable (i : ι) : ∀ᶠ y in 𝓝 x,
        SignType.sign (eval y (P i)) = SignType.sign (eval x (P i)) := by
      by_cases hp : P i = 0
      · exact Eventually.of_forall fun y => by simp [hp]
      · exact sign_stable _ _ (fun h => hf ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,h⟩)
    have together := Filter.eventually_all.mpr stable
    have inside : x ∈ interior s := mem_interior_iff_mem_nhds.mpr (together.mono fun y eqn =>
      (description y).mpr ((funext eqn).symm ▸ (description x).mp hx))
    rw [thin] at inside
    exact inside
  obtain ⟨i,hi,h⟩ := factor
  rw [map_prod]
  exact Finset.prod_eq_zero hi h

end W863ThinPolynomial
