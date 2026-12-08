import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic

namespace E138Regularity.Higher.Majority
open MvPolynomial

/-- Physical coordinates after adjoining one genuine row variable. -/
def physicalCons {ι K : Type*} (t : K) (w : ι→K) : Option ι→K
  | none => t
  | some i => w i

/-- Adjoin a physical variable to the independently recovered polynomial
intercept and slope on the remaining original coordinates. -/
noncomputable def adjoinPhysicalAxis {ι K : Type*} [Field K]
    (a b : MvPolynomial ι K) : MvPolynomial (Option ι) K :=
  rename some a + rename some b * X none

theorem eval_adjoinPhysicalAxis {ι K : Type*} [Field K] (a b : MvPolynomial ι K)
    (t : K) (w : ι→K) :
    eval (physicalCons t w) (adjoinPhysicalAxis a b)=eval w a+eval w b*t := by
  simp [adjoinPhysicalAxis,eval_rename,physicalCons,Function.comp_def]

theorem degree_adjoinPhysicalAxis {ι K : Type*} [Field K] (a b : MvPolynomial ι K)
    (da : ∀ i, a.degreeOf i≤1) (db : ∀ i, b.degreeOf i≤1) :
    ∀ j, (adjoinPhysicalAxis a b).degreeOf j≤1 := by
  classical
  have absent (p : MvPolynomial ι K) : (rename some p).degreeOf none=0 := by
    by_contra h
    obtain ⟨i,_,e⟩ := mem_vars_rename some p (mem_vars_iff_degreeOf_ne_zero.mpr h)
    cases e
  intro j
  apply (degreeOf_add_le j _ _).trans
  cases j with
  | none =>
    apply max_le
    · rw [absent]
      omega
    · apply (degreeOf_mul_le none _ _).trans
      rw [absent,degreeOf_X_self]
      omega
  | some i =>
    apply max_le
    · rw [degreeOf_rename_of_injective Option.some_injective]
      exact da i
    · rw [degreeOf_mul_X_of_ne _ (by simp),degreeOf_rename_of_injective Option.some_injective]
      exact db i

/-- Inductive lift using two fixed occupied-row extensions. Only the
other coordinates use polynomials. Every physical site in the entire
nonlinear domain of the held coordinates is recovered simultaneously. -/
theorem full_physical_axis_from_two_boundary_models {ι K Z : Type*} [Field K]
    (coord : Z→ι→K) (D : Set Z) (F : K→Z→K) (t₀ t₁ : K) (distinct : t₀≠t₁)
    (P₀ P₁ : MvPolynomial ι K) (deg₀ : ∀ i, P₀.degreeOf i≤1) (deg₁ : ∀ i, P₁.degreeOf i≤1)
    (boundary₀ : ∀ z∈D, eval (coord z) P₀=F t₀ z)
    (boundary₁ : ∀ z∈D, eval (coord z) P₁=F t₁ z)
    (rows : ∀ z∈D, ∃ a b : K, ∀ t, F t z=a+t*b) :
    ∃ P : MvPolynomial (Option ι) K, (∀ j, P.degreeOf j≤1) ∧
      ∀ z∈D, ∀ t, eval (physicalCons t (coord z)) P=F t z := by
  let v := (t₁-t₀)⁻¹
  let A := C (t₁*v)*P₀+C (-t₀*v)*P₁
  let B := C (-v)*P₀+C v*P₁
  have linear (s t : K) (i : ι) : (C s*P₀+C t*P₁).degreeOf i≤1 :=
    (degreeOf_add_le i _ _).trans <| max_le ((degreeOf_C_mul_le P₀ i s).trans (deg₀ i))
      ((degreeOf_C_mul_le P₁ i t).trans (deg₁ i))
  refine ⟨adjoinPhysicalAxis A B,degree_adjoinPhysicalAxis A B (linear _ _) (linear _ _),?_⟩
  intro z hz t
  rw [eval_adjoinPhysicalAxis]
  obtain ⟨a,b,aff⟩ := rows z hz
  simp only [A,B,map_add,map_mul,eval_C,boundary₀ z hz,boundary₁ z hz,aff]
  dsimp [v]
  field_simp [sub_ne_zero.mpr distinct.symm]
  <;> ring

end E138Regularity.Higher.Majority
