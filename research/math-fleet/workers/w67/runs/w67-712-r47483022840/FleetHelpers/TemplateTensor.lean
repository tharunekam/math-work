import FleetHelpers.TemplateCompression
import Mathlib.Tactic.LinearCombination

/-! A cubic template is represented by its finite list of weighted words. Repeated
letters and repeated words are allowed. A symmetric rule can use all its ordered
words with coefficient one, or use their multinomial multiplicities. -/
noncomputable section
namespace FleetHelpers.TemplateTensor
open scoped BigOperators
open FleetHelpers.TemplateCompression

structure Word (I : Type*) where
  weight : ℝ
  a : I
  b : I
  c : I

def value {I : Type*} : List (Word I) → (I → ℝ) → ℝ
  | [], _ => 0
  | t::es, w => t.weight*w t.a*w t.b*w t.c + value es w

/-- Coefficient of s² in the objective at w + s d. -/
def quad {I : Type*} : List (Word I) → (I → ℝ) → (I → ℝ) → ℝ
  | [], _, _ => 0
  | t::es, w, d => t.weight*(w t.a*d t.b*d t.c + d t.a*w t.b*d t.c +
      d t.a*d t.b*w t.c) + quad es w d

theorem directional_chord {I : Type*} (es : List (Word I)) (w d : I → ℝ) (x y : ℝ) :
    x*value es (fun i => w i+y*d i) + y*value es (fun i => w i-x*d i) -
      (x+y)*value es w = x*y*(x+y)*(quad es w d+(y-x)*value es d) := by
  induction es with
  | nil => simp [value, quad]
  | cons t es ih =>
    simp only [value, quad]
    linear_combination ih

def unit {I : Type*} [DecidableEq I] (i k : I) : ℝ := if i = k then 1 else 0

def direction {I : Type*} [DecidableEq I] (a b k : I) : ℝ := unit a k - unit b k

theorem endpoint_vectors {I : Type*} [DecidableEq I] (w : I → ℝ) {a b : I} (hne : a ≠ b) :
    (fun k => w k+w b*direction a b k) = merge w a b ∧
    (fun k => w k-w a*direction a b k) = merge w b a := by
  constructor <;> funext k
  all_goals
    by_cases ha : a = k
    · subst k
      simp [merge, direction, unit, hne, hne.symm]
    by_cases hb : b = k
    · subst k
      simp [merge, direction, unit, hne, hne.symm, add_comm]
    simp [merge, direction, unit, ha, hb, Ne.symm ha, Ne.symm hb]

theorem quad_add {I : Type*} (es : List (Word I)) (w v d : I → ℝ) :
    quad es (fun i => w i+v i) d = quad es w d+quad es v d := by
  induction es with
  | nil => simp [quad]
  | cons t es ih => simp only [quad, ih]; ring

theorem quad_smul {I : Type*} (es : List (Word I)) (w d : I → ℝ) (s : ℝ) :
    quad es (fun i => s*w i) d = s*quad es w d := by
  induction es with
  | nil => simp [quad]
  | cons t es ih => simp only [quad, ih]; ring

theorem basis_sum {I : Type*} [Fintype I] [DecidableEq I] (es : List (Word I))
    (w d : I → ℝ) : quad es w d = ∑ k, w k*quad es (unit k) d := by
  classical
  have h (s : Finset I) :
      quad es (fun i => ∑ k ∈ s, w k*unit k i) d = ∑ k ∈ s, w k*quad es (unit k) d := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, zero_mul] using quad_smul es w d 0
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [quad_add, quad_smul, ih]
  simpa [unit, mul_ite] using h Finset.univ

/-- A nonedge in the obstruction graph is recognised by finite, per-colour
inequalities. No optimisation oracle or quotient template is used. -/
def compatible {I : Type*} [DecidableEq I] (es : List (Word I)) (a b : I) : Prop :=
  ∀ k, 0 ≤ quad es (unit k) (direction a b) +
    (unit k b-unit k a)*value es (direction a b)

theorem admissible_endpoint {I : Type*} [Fintype I] [DecidableEq I] (es : List (Word I))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {a b : I} (hab : a ≠ b)
    (ha : 0 < w a) (hb : 0 < w b) (hc : compatible es a b) :
    value es w ≤ value es (merge w a b) ∨ value es w ≤ value es (merge w b a) := by
  classical
  let d := direction a b
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun k _ => mul_nonneg (hw k) (hc k))
  change 0 ≤ ∑ k, w k*(quad es (unit k) d + (unit k b-unit k a)*value es d) at hn
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul] at hn
  simp only [mul_sub, Finset.sum_sub_distrib] at hn
  have coef : 0 ≤ quad es w d+(w b-w a)*value es d := by
    simpa [← basis_sum, unit, mul_ite] using hn
  have hh := directional_chord es w d (w a) (w b)
  obtain ⟨e₁, e₂⟩ := endpoint_vectors w hab
  change (fun k => w k+w b*d k) = _ at e₁
  change (fun k => w k-w a*d k) = _ at e₂
  rw [e₁, e₂] at hh
  apply endpoint_of_chord ha hb
  apply sub_nonneg.mp
  rw [hh]
  exact mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (add_nonneg ha.le hb.le)) coef

/-- Every nonnegative profile has a dominating profile of the same total mass
whose distinct positive colours all fail the finite compression test. -/
theorem obstruction_support {I : Type*} [Fintype I] [DecidableEq I] (es : List (Word I))
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = (∑ i, x i) ∧ value es x ≤ value es w ∧
      ∀ a ∈ support w, ∀ b ∈ support w, a ≠ b → ¬compatible es a b := by
  classical
  apply compress_to_clique (value es) (fun a b => ¬compatible es a b) _ x hx
  intro w hw a ha b hb hne h
  exact admissible_endpoint es w hw hne (Finset.mem_filter.mp ha).2
    (Finset.mem_filter.mp hb).2 (Classical.not_not.mp h)


/-- An upper bound on profiles supported on obstruction cliques holds on the
whole nonnegative simplex, in every finite arity. -/
theorem upper_of_cliques {I : Type*} [Fintype I] [DecidableEq I] (es : List (Word I))
    (s U : ℝ) (bound : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = s →
      (∀ a ∈ support w, ∀ b ∈ support w, a ≠ b → ¬compatible es a b) → value es w ≤ U)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = s) : value es x ≤ U := by
  obtain ⟨w,hn,hm,hv,hc⟩ := obstruction_support es x hx
  exact hv.trans (bound w hn (hm.trans hs) hc)

end FleetHelpers.TemplateTensor
