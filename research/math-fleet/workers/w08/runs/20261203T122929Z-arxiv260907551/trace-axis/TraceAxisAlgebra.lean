import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace MidpointRigidity.TraceAxis

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The quartic obstruction for the cubic tensor determined by the axis vector `a`,
when the derivative of the axis is `A`. -/
def obstruction (a : V) (A : V →L[ℝ] V) (h : V) : V :=
  (12 * ⟪a, h⟫_ℝ * ⟪h, A h⟫_ℝ - 2 * ⟪h, h⟫_ℝ * ⟪a, A h⟫_ℝ
    + 10 * ⟪h, h⟫_ℝ * ⟪A a, h⟫_ℝ) • h +
    (2 * ⟪h, h⟫_ℝ * ⟪h, A h⟫_ℝ) • a + (5 * ⟪h, h⟫_ℝ ^ 2) • A a

/-- Raising one index of the symmetric cubic tensor determined by an axis. -/
def axisTensor (a u v : V) : V :=
  ⟪a, u⟫_ℝ • v + ⟪a, v⟫_ℝ • u + ⟪u, v⟫_ℝ • a

/-- Substitution into the three terms of the published quartic obstruction. -/
theorem obstruction_expansion (a : V) (A : V →L[ℝ] V) (h : V) :
    (2 : ℝ) • axisTensor a h (axisTensor (A h) h h) +
    (5 : ℝ) • axisTensor (A (axisTensor a h h)) h h -
    (4 : ℝ) • axisTensor (A h) h (axisTensor a h h) = obstruction a A h := by
  apply ext_inner_right ℝ
  intro w
  simp only [axisTensor, obstruction, inner_add_left, inner_add_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, map_add, map_smul,
    real_inner_comm]
  ring

/-- Vanishing of the trace-axis obstruction at a nonzero axis annihilates the
axis and forces its derivative to be skew-adjoint. -/
theorem annihilates_axis_and_skew (a : V) (A : V →L[ℝ] V) (ha : a ≠ 0)
    (vanish : ∀ h, obstruction a A h = 0) :
    A a = 0 ∧ ∀ u v, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ := by
  have probe (h y : V) :
      (12 * ⟪a, h⟫_ℝ * ⟪h, A h⟫_ℝ - 2 * ⟪h, h⟫_ℝ * ⟪a, A h⟫_ℝ
        + 10 * ⟪h, h⟫_ℝ * ⟪A a, h⟫_ℝ) * ⟪h, y⟫_ℝ +
      (2 * ⟪h, h⟫_ℝ * ⟪h, A h⟫_ℝ) * ⟪a, y⟫_ℝ +
      (5 * ⟪h, h⟫_ℝ ^ 2) * ⟪A a, y⟫_ℝ = 0 := by
    simpa only [obstruction, inner_add_left, real_inner_smul_left, inner_zero_left]
      using congrArg (fun z : V => ⟪z, y⟫_ℝ) (vanish h)
  have aa_pos : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.mpr ha
  have axis_pair : ⟪a, A a⟫_ℝ = 0 := by
    have h := probe a a
    rw [real_inner_comm a (A a)] at h
    have e : (27 * ⟪a, a⟫_ℝ ^ 2) * ⟪a, A a⟫_ℝ = 0 := by linear_combination h
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  have Aa : A a = 0 := by
    have h := probe a (A a)
    simp only [axis_pair, real_inner_comm a (A a), mul_zero, add_zero,
      sub_zero, zero_add] at h
    exact (inner_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity)))
  have perpendicular (h : V) (hperp : ⟪a, h⟫_ℝ = 0) :
      ⟪a, A h⟫_ℝ = 0 ∧ ⟪h, A h⟫_ℝ = 0 := by
    by_cases hh : h = 0
    · simp [hh]
    have hh_pos : 0 < ⟪h, h⟫_ℝ := real_inner_self_pos.mpr hh
    have b := probe h h
    have g := probe h a
    simp only [Aa, hperp, real_inner_comm a h, inner_zero_left, mul_zero, zero_mul, zero_sub,
      add_zero, zero_add] at b g
    have hb : (2 * ⟪h, h⟫_ℝ ^ 2) * ⟪a, A h⟫_ℝ = 0 := by linear_combination -b
    have hg : (2 * ⟪h, h⟫_ℝ * ⟪a, a⟫_ℝ) * ⟪h, A h⟫_ℝ = 0 := by linear_combination g
    exact ⟨(mul_eq_zero.mp hb).resolve_left (by positivity),
      (mul_eq_zero.mp hg).resolve_left (by positivity)⟩
  have quadratic (v : V) : ⟪v, A v⟫_ℝ = 0 := by
    let s : ℝ := ⟪a, v⟫_ℝ / ⟪a, a⟫_ℝ
    let w := v - s • a
    have hw : ⟪a, w⟫_ℝ = 0 := by
      simp only [w, s, inner_sub_right, real_inner_smul_right]
      field_simp [aa_pos.ne']
      ring
    have hwA : A w = A v := by simp [w, Aa]
    obtain ⟨h1, h2⟩ := perpendicular w hw
    rw [hwA] at h1 h2
    simpa only [w, inner_sub_left, real_inner_smul_left, h1, mul_zero, sub_zero] using h2
  refine ⟨Aa, fun u v => ?_⟩
  have h := quadratic (u + v)
  simp only [map_add, inner_add_left, inner_add_right, quadratic, add_zero, zero_add] at h
  rw [real_inner_comm v (A u)]
  linear_combination h

end MidpointRigidity.TraceAxis
