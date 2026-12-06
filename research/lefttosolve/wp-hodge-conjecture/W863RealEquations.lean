import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Choose

/-! # Real equations for complex polynomial zero sets

A complex polynomial splits into two real polynomials whenever each input
coordinate does. A family indexed by `ι` then gives real equations indexed
by `ι × Bool`. This also handles a variable and its complex conjugate. -/

namespace W863RealEquations

open MvPolynomial
universe u v w
variable {σ : Type u} {τ : Type v} {ι : Type w}

/-- Split polynomial evaluation into its real and imaginary parts, using
the supplied real polynomials for each variable. -/
theorem components (z : (τ → ℝ) → σ → ℂ) (a b : σ → MvPolynomial τ ℝ)
    (coords : ∀ x i, (z x i).re = eval x (a i) ∧ (z x i).im = eval x (b i))
    (p : MvPolynomial σ ℂ) :
    ∃ r s : MvPolynomial τ ℝ, ∀ x,
      (eval (z x) p).re = eval x r ∧ (eval (z x) p).im = eval x s := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c.re, C c.im, fun _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨r, s, h⟩ := hp
    obtain ⟨t, u, g⟩ := hq
    refine ⟨r + t, s + u, fun x => ?_⟩
    constructor
    · simp only [map_add, Complex.add_re, (h x).1, (g x).1]
    · simp only [map_add, Complex.add_im, (h x).2, (g x).2]
  | mul_X p i hp =>
    obtain ⟨r, s, h⟩ := hp
    refine ⟨r * a i - s * b i, r * b i + s * a i, fun x => ?_⟩
    constructor
    · simp only [map_mul, eval_X, Complex.mul_re, (h x).1, (h x).2,
        (coords x i).1, (coords x i).2, map_sub]
    · simp only [map_mul, eval_X, Complex.mul_im, (h x).1, (h x).2,
        (coords x i).1, (coords x i).2, map_add]

/-- Replace every complex equation by its two real component equations. -/
theorem zeros (z : (τ → ℝ) → σ → ℂ) (a b : σ → MvPolynomial τ ℝ)
    (coords : ∀ x i, (z x i).re = eval x (a i) ∧ (z x i).im = eval x (b i))
    (P : ι → MvPolynomial σ ℂ) :
    ∃ Q : ι × Bool → MvPolynomial τ ℝ, ∀ x,
      (∀ i, eval (z x) (P i) = 0) ↔ ∀ t, eval x (Q t) = 0 := by
  classical
  choose r s h using fun i => components z a b coords (P i)
  let Q : ι × Bool → MvPolynomial τ ℝ := fun t => if t.2 then s t.1 else r t.1
  refine ⟨Q, fun x => ⟨?_, ?_⟩⟩
  · intro vanishes t
    obtain ⟨i, flag⟩ := t
    cases flag
    · change eval x (r i) = 0
      simpa only [vanishes i, Complex.zero_re] using (h i x).1.symm
    · change eval x (s i) = 0
      simpa only [vanishes i, Complex.zero_im] using (h i x).2.symm
  · intro vanishes i
    exact Complex.ext ((h i x).1.trans (vanishes (i, false)))
      ((h i x).2.trans (vanishes (i, true)))

/-- Complex equations restricted to real-valued variables. -/
theorem real_zeros (P : ι → MvPolynomial σ ℂ) :
    ∃ Q : ι × Bool → MvPolynomial σ ℝ, ∀ x : σ → ℝ,
      (∀ i, eval (fun j => (x j : ℂ)) (P i) = 0) ↔ ∀ t, eval x (Q t) = 0 :=
  zeros (fun x i => (x i : ℂ)) X (fun _ => 0) (fun _ _ => by simp) P

/-- The two complex variables attached to each entry are the entry and its
conjugate, in that order. -/
noncomputable def conjugateCoordinates (M : σ → ℂ) : Bool × σ → ℂ
  | (false, i) => M i
  | (true, i) => star (M i)

/-- The corresponding independent real variables are the real and
imaginary parts of each entry. -/
def realCoordinates (M : σ → ℂ) : Bool × σ → ℝ
  | (false, i) => (M i).re
  | (true, i) => (M i).im

private def fromCoordinates (x : Bool × σ → ℝ) (i : σ) : ℂ :=
  ⟨x (false, i), x (true, i)⟩

/-- Equations in entries and conjugate entries cut out the same set as
real polynomial equations in the actual real and imaginary parts. -/
theorem conjugate_zeros (P : ι → MvPolynomial (Bool × σ) ℂ) :
    ∃ Q : ι × Bool → MvPolynomial (Bool × σ) ℝ, ∀ M : σ → ℂ,
      (∀ i, eval (conjugateCoordinates M) (P i) = 0) ↔
        ∀ t, eval (realCoordinates M) (Q t) = 0 := by
  let z := fun x : Bool × σ → ℝ => conjugateCoordinates (fromCoordinates x)
  let a : Bool × σ → MvPolynomial (Bool × σ) ℝ := fun t => X (false, t.2)
  let b : Bool × σ → MvPolynomial (Bool × σ) ℝ :=
    fun t => if t.1 then -X (true, t.2) else X (true, t.2)
  have coords (x : Bool × σ → ℝ) (t : Bool × σ) :
      (z x t).re = eval x (a t) ∧ (z x t).im = eval x (b t) := by
    obtain ⟨flag, i⟩ := t
    cases flag <;> simp [z, a, b, conjugateCoordinates, fromCoordinates]
  obtain ⟨Q, hQ⟩ := zeros z a b coords P
  refine ⟨Q, fun M => ?_⟩
  have eta : fromCoordinates (realCoordinates M) = M :=
    funext fun _ => Complex.ext rfl rfl
  simpa only [z, eta] using hQ (realCoordinates M)

end W863RealEquations
