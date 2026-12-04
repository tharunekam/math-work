import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Seven distinct binary squared-spoke profiles have independent quadratic
feature columns. The circle interpolation test below is a second exact
certificate used after the distance colors have been specialized. -/

namespace BinarySpokeProfiles

noncomputable section

/-- The three bits of the lexicographically enumerated cube, as real numbers. -/
def bit₁ : Fin 8 → ℝ := ![0,0,0,0,1,1,1,1]
def bit₂ : Fin 8 → ℝ := ![0,0,1,1,0,0,1,1]
def bit₃ : Fin 8 → ℝ := ![0,1,0,1,0,1,0,1]

/-- The quadratic feature expression from three squared spokes. -/
def feature (a b c d e f g s t u : ℝ) : ℝ :=
  let x := t-s
  let y := u-s
  a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*s

private theorem completeCube (v : Fin 8 → ℝ) (missing : Fin 8)
    (rel : v 0 - v 1 - v 2 + v 3 - v 4 + v 5 + v 6 - v 7 = 0)
    (h : ∀ j : Fin 8, j ≠ missing → v j = 0) : ∀ j, v j = 0 := by
  have omitted : v missing = 0 := by
    fin_cases missing
    · rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)] at rel
      simpa using rel
    · rw [h 0 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)] at rel
      simpa using rel
    · rw [h 0 (by decide), h 1 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)] at rel
      simpa using rel
    · rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)] at rel
      simpa using rel
    · rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)] at rel
      simpa using rel
    · rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 6 (by decide), h 7 (by decide)] at rel
      simpa using rel
    · rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 7 (by decide)] at rel
      simpa using rel
    · rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide)] at rel
      simpa using rel
  intro j
  by_cases hj : j = missing
  · simpa [hj] using omitted
  · exact h j hj

/-- The seven feature columns restricted to any seven of the eight binary
profiles admit only the trivial real linear relation. -/
theorem sevenProfilesIndependent (missing : Fin 8) (a b c d e f g : ℝ)
    (h : ∀ j : Fin 8, j ≠ missing → feature a b c d e f g (bit₁ j) (bit₂ j) (bit₃ j) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  let v (j : Fin 8) := feature a b c d e f g (bit₁ j) (bit₂ j) (bit₃ j)
  change ∀ j : Fin 8, j ≠ missing → v j = 0 at h
  have rel : v 0 - v 1 - v 2 + v 3 - v 4 + v 5 + v 6 - v 7 = 0 := by
    change  feature a b c d e f g 0 0 0 - feature a b c d e f g 0 0 1 - feature a b c d e f g 0 1 0 + feature a b c d e f g 0 1 1 - feature a b c d e f g 1 0 0 + feature a b c d e f g 1 0 1 + feature a b c d e f g 1 1 0 - feature a b c d e f g 1 1 1 = 0
    simp only [feature]
    ring
  have allv := completeCube v missing rel h
  have t0 : feature a b c d e f g 0 0 0 = 0 := allv 0
  have t1 : feature a b c d e f g 0 0 1 = 0 := allv 1
  have t2 : feature a b c d e f g 0 1 0 = 0 := allv 2
  have t3 : feature a b c d e f g 0 1 1 = 0 := allv 3
  have t4 : feature a b c d e f g 1 0 0 = 0 := allv 4
  have t5 : feature a b c d e f g 1 0 1 = 0 := allv 5
  have t6 : feature a b c d e f g 1 1 0 = 0 := allv 6
  have t7 : feature a b c d e f g 1 1 1 = 0 := allv 7
  norm_num [feature] at t0 t1 t2 t3 t4 t5 t6 t7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination t0
  · linear_combination -(1 / 2) * t1 + (1 / 2) * t3 - (1 / 2) * t4 + (1 / 2) * t6
  · linear_combination -(1 / 2) * t2 + (1 / 2) * t3 - (1 / 2) * t4 + (1 / 2) * t5
  · linear_combination -t0 + (1 / 2) * t1 + t2 - (1 / 2) * t3 + (1 / 2) * t4 - (1 / 2) * t6
  · linear_combination t0 - t1 - t2 + t3
  · linear_combination -t0 + t1 + (1 / 2) * t2 - (1 / 2) * t3 + (1 / 2) * t4 - (1 / 2) * t5
  · linear_combination -t1 - t2 + t3 - t4 + t5 + t6

/-- In particular the first bit cannot be a real quadratic function of the two
spoke differences on any seven distinct binary triples. -/
theorem noQuadraticOnSeven (missing : Fin 8) (a b c d e f : ℝ) :
    ¬ ∀ j : Fin 8, j ≠ missing → feature a b c d e f (-1) (bit₁ j) (bit₂ j) (bit₃ j) = 0 := by
  intro h
  have hn := (sevenProfilesIndependent missing a b c d e f (-1) h).2.2.2.2.2.2
  norm_num at hn

/-- No nonzero quadratic vanishes at the six interpolation nodes used for a
fixed first-radius shell. -/
theorem conicInterpolation (a b c d e f : ℝ)
    (h : ∀ p ∈ ({(0,0),(1,0),(2,0),(0,1),(0,2),(1,1)} : Finset (ℝ × ℝ)),
      a + b*p.1 + c*p.2 + d*p.1^2 + e*p.1*p.2 + f*p.2^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have h0 := h (0,0) (by simp)
  have h1 := h (1,0) (by simp)
  have h2 := h (2,0) (by simp)
  have h3 := h (0,1) (by simp)
  have h4 := h (0,2) (by simp)
  have h5 := h (1,1) (by simp)
  clear h
  norm_num at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h0
  · linear_combination -(3 / 2) * h0 + 2 * h1 - (1 / 2) * h2
  · linear_combination -(3 / 2) * h0 + 2 * h3 - (1 / 2) * h4
  · linear_combination (1 / 2) * h0 - h1 + (1 / 2) * h2
  · linear_combination h0 - h1 - h3 + h5
  · linear_combination (1 / 2) * h0 - h3 + (1 / 2) * h4

/-- For pins at the origin, `(a,b)` and `(c,d)`, these exact squared spokes
satisfy the displayed quadratic relation in the two spoke differences. Its
leading coefficient on the first spoke is nonzero for noncollinear pins. -/
theorem threePinIdentity (a b c d z w : ℝ) :
    let s := z^2 + w^2
    let t := (z-a)^2 + (w-b)^2
    let u := (z-c)^2 + (w-d)^2
    let x := t-s
    let y := u-s
    4*(a*d-b*c)^2*s = (d*(a^2+b^2-x)-b*(c^2+d^2-y))^2 +
      (a*(c^2+d^2-y)-c*(a^2+b^2-x))^2 := by
  dsimp
  ring

#print axioms sevenProfilesIndependent
#print axioms noQuadraticOnSeven
#print axioms conicInterpolation
#print axioms threePinIdentity

end

end BinarySpokeProfiles
