import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A polynomial relation for a graph described by finitely many signs

The variable `none` is the output of the function. A unique output cannot
lie in an open interval where every defining sign is constant. In fact a
test vanishing at the output must be nonzero somewhere on that same fiber. -/

namespace W863SignGraph

open Filter MvPolynomial Set
open scoped Topology

universe u v
variable {σ : Type u} {ι : Type v}

/-- Evaluation with fixed parameters and one varying output. -/
def point (x : σ → ℝ) (y : ℝ) : Option σ → ℝ
  | none => y
  | some i => x i

noncomputable def signs (P : ι → MvPolynomial (Option σ) ℝ) (x : σ → ℝ) (y : ℝ) :
    ι → SignType := fun i => SignType.sign (eval (point x y) (P i))

private theorem fiber_continuous (x : σ → ℝ) (p : MvPolynomial (Option σ) ℝ) :
    Continuous fun y => eval (point x y) p := by
  have h : Continuous (point x) := by
    apply continuous_pi
    intro i
    cases i with
    | none => exact continuous_id
    | some i => exact continuous_const
  exact p.continuous_eval.comp h

private theorem sign_stable (g : ℝ → ℝ) (hg : Continuous g) (b : ℝ) (hb : g b ≠ 0) :
    ∀ᶠ y in 𝓝 b, SignType.sign (g y) = SignType.sign (g b) := by
  rcases lt_or_gt_of_ne hb with neg | pos
  · have near : ∀ᶠ y in 𝓝 b, g y < 0 := hg.continuousAt (Iio_mem_nhds neg)
    exact near.mono fun _ hy => (sign_neg hy).trans (sign_neg neg).symm
  · have near : ∀ᶠ y in 𝓝 b, 0 < g y := hg.continuousAt (Ioi_mem_nhds pos)
    exact near.mono fun _ hy => (sign_pos hy).trans (sign_pos pos).symm

/-- One test vanishes at the unique output and is not identically zero on
its output fiber. Constant and identically vanishing tests are allowed. -/
theorem vanishing_factor [Finite ι] (P : ι → MvPolynomial (Option σ) ℝ)
    (x : σ → ℝ) (b : ℝ) (accept : (ι → SignType) → Prop)
    (unique : ∀ y, accept (signs P x y) ↔ y = b) :
    ∃ i, eval (point x b) (P i) = 0 ∧ ∃ y, eval (point x y) (P i) ≠ 0 := by
  classical
  by_contra noFactor
  have stable (i : ι) : ∀ᶠ y in 𝓝 b, signs P x y i = signs P x b i := by
    by_cases active : ∃ y, eval (point x y) (P i) ≠ 0
    · exact sign_stable _ (fiber_continuous x (P i)) b (fun zero => noFactor ⟨i, zero, active⟩)
    · have zero (y : ℝ) : eval (point x y) (P i) = 0 :=
        Classical.byContradiction fun ne => active ⟨y, ne⟩
      exact Eventually.of_forall fun y => by simp only [signs, zero]
  have allStable : ∀ᶠ y in 𝓝 b, ∀ i, signs P x y i = signs P x b i :=
    Filter.eventually_all.mpr stable
  have fixed : ∀ᶠ y in 𝓝 b, y = b := allStable.mono fun y h =>
    (unique y).mp ((funext h).symm ▸ (unique b).mpr rfl)
  have punctured : ∀ᶠ y in 𝓝[≠] b, y = b := fixed.filter_mono nhdsWithin_le_nhds
  have apart : ∀ᶠ y in 𝓝[≠] b, y ≠ b := self_mem_nhdsWithin
  obtain ⟨y, hy, hne⟩ := (punctured.and apart).exists
  exact hne hy

/-- Multiply just the globally nonzero test polynomials. -/
noncomputable def eliminant [Fintype ι] (P : ι → MvPolynomial (Option σ) ℝ) :
    MvPolynomial (Option σ) ℝ := by
  classical
  exact (Finset.univ.filter fun i => P i ≠ 0).prod P

theorem eliminant_ne_zero [Fintype ι] (P : ι → MvPolynomial (Option σ) ℝ) :
    eliminant P ≠ 0 := by
  classical
  unfold eliminant
  exact Finset.prod_ne_zero_iff.mpr fun _ hi => (Finset.mem_filter.mp hi).2

/-- A finite sign description of a graph on an arbitrary domain gives a
single nonzero polynomial vanishing on its graph. The truth predicate may
also depend on the parameters. -/
theorem polynomial_of_graph [Fintype ι] (P : ι → MvPolynomial (Option σ) ℝ)
    (D : Set (σ → ℝ)) (f : (σ → ℝ) → ℝ) (accept : (σ → ℝ) → (ι → SignType) → Prop)
    (graph : ∀ x ∈ D, ∀ y, accept x (signs P x y) ↔ y = f x) :
    eliminant P ≠ 0 ∧ ∀ x ∈ D, eval (point x (f x)) (eliminant P) = 0 := by
  classical
  refine ⟨eliminant_ne_zero P, ?_⟩
  intro x hx
  obtain ⟨i, zero, y, active⟩ := vanishing_factor P x (f x) (accept x) (graph x hx)
  have nonzero : P i ≠ 0 := fun eqn => active (by rw [eqn, map_zero])
  rw [eliminant, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, nonzero⟩) zero

end W863SignGraph
