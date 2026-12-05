import FleetHelpers.TemplateTensor
import Mathlib.Tactic.Positivity

/-! Shadow-graph compression for simple triples, and the exact six-class
bound for the complete simple triple template. -/
noncomputable section
namespace FleetHelpers.TemplateShadow
open scoped BigOperators
open FleetHelpers.TemplateCompression FleetHelpers.TemplateTensor

/-- At least two of the three positions avoid the chosen pair of colours. -/
def sparseAt {I : Type*} (a b : I) (t : Word I) : Prop :=
  let outside := fun k => a ≠ k ∧ b ≠ k
  (outside t.a ∧ outside t.b) ∨ (outside t.a ∧ outside t.c) ∨
    (outside t.b ∧ outside t.c)

theorem sparse_zero {I : Type*} [DecidableEq I] (es : List (Word I)) (a b : I)
    (h : ∀ t ∈ es, sparseAt a b t) (w : I → ℝ) :
    quad es w (direction a b) = 0 ∧ value es (direction a b) = 0 := by
  have outside (i : I) (hn : a ≠ i ∧ b ≠ i) : direction a b i = 0 := by
    simp [direction, unit, hn.1, hn.2]
  induction es with
  | nil => simp [quad, value]
  | cons t es ih =>
    have ht := h t (List.mem_cons_self ..)
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp [quad, value, outside _ h₁, outside _ h₂, tail.1, tail.2]

theorem sparse_compatible {I : Type*} [DecidableEq I] (es : List (Word I)) (a b : I)
    (h : ∀ t ∈ es, sparseAt a b t) : compatible es a b := by
  intro k
  obtain ⟨h₂,h₃⟩ := sparse_zero es a b h (unit k)
  simp [h₂,h₃]

/-- In a simple template, two different positions in a word have different
colours. Consequently the graph in this conclusion is the ordinary 2-shadow. -/
theorem sparse_support {I : Type*} [Fintype I] [DecidableEq I] (es : List (Word I))
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = (∑ i, x i) ∧ value es x ≤ value es w ∧
      ∀ a ∈ support w, ∀ b ∈ support w, a ≠ b → ∃ t ∈ es, ¬sparseAt a b t := by
  classical
  obtain ⟨w,hn,hm,hv,hs⟩ := obstruction_support es x hx
  refine ⟨w,hn,hm,hv,?_⟩
  intro a ha b hb hab
  by_contra h
  apply hs a ha b hb hab
  apply sparse_compatible
  intro t ht
  by_contra h'
  exact h ⟨t,ht,h'⟩

/-- Ordered mass of triples of distinct colours from six classes. -/
def fullSix (a b c d e f : ℝ) : ℝ :=
  6*(a*b*c+a*b*d+a*b*e+a*b*f+a*c*d+a*c*e+a*c*f+a*d*e+a*d*f+a*e*f+b*c*d+b*c*e+b*c*f+b*d*e+b*d*f+b*e*f+c*d*e+c*d*f+c*e*f+d*e*f)

/-- Every bracket is nonnegative on the nonnegative orthant. -/
theorem six_squares (a b c d e f : ℝ) :
    20*(a+b+c+d+e+f)^3-36*fullSix a b c d e f =
    (a-b)^2*(4*(a+b)+16*(c+d+e+f)) +
    (a-c)^2*(4*(a+c)+16*(b+d+e+f)) +
    (a-d)^2*(4*(a+d)+16*(b+c+e+f)) +
    (a-e)^2*(4*(a+e)+16*(b+c+d+f)) +
    (a-f)^2*(4*(a+f)+16*(b+c+d+e)) +
    (b-c)^2*(4*(b+c)+16*(a+d+e+f)) +
    (b-d)^2*(4*(b+d)+16*(a+c+e+f)) +
    (b-e)^2*(4*(b+e)+16*(a+c+d+f)) +
    (b-f)^2*(4*(b+f)+16*(a+c+d+e)) +
    (c-d)^2*(4*(c+d)+16*(a+b+e+f)) +
    (c-e)^2*(4*(c+e)+16*(a+b+d+f)) +
    (c-f)^2*(4*(c+f)+16*(a+b+d+e)) +
    (d-e)^2*(4*(d+e)+16*(a+b+c+f)) +
    (d-f)^2*(4*(d+f)+16*(a+b+c+e)) +
    (e-f)^2*(4*(e+f)+16*(a+b+c+d)) := by
  unfold fullSix
  ring

theorem six_upper (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    fullSix a b c d e f ≤ (5/9)*(a+b+c+d+e+f)^3 := by
  have h : 0 ≤ 20*(a+b+c+d+e+f)^3-36*fullSix a b c d e f := by
    rw [six_squares]
    positivity
  linarith only [h]

end FleetHelpers.TemplateShadow
