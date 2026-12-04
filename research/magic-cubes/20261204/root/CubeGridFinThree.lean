import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import CubeGridReduction

/-! Exact statement-level bridge. This proves equivalence to an additive
    cube-grid existence problem; it does not prove either side exists. -/
namespace CubeGridResearch

abbrev Matrix3 := Fin 3 → Fin 3 → ℕ
abbrev Cell := Fin 3 × Fin 3

def gridOf (m : Matrix3) : Grid :=
  ⟨m 0 0,m 0 1,m 0 2,m 1 0,m 1 1,m 1 2,m 2 0,m 2 1,m 2 2⟩

def cellPermutation : Cell ≃ Cell where
  toFun p := (p.1+p.2,p.1+2*p.2)
  invFun p := (2*p.1-p.2,p.2-p.1)
  left_inv := by decide
  right_inv := by decide

def relabel (φ : Cell ≃ Cell) (m : Matrix3) : Matrix3 :=
  fun i j => m (φ (i,j)).1 (φ (i,j)).2

theorem cancel_relabel (φ : Cell ≃ Cell) (m : Matrix3) :
    relabel φ (relabel φ.symm m) = m := by
  funext i j
  simp [relabel]

theorem injective_relabel (φ : Cell ≃ Cell) {m : Matrix3} (h : m.Injective2) :
    (relabel φ m).Injective2 := by
  intro a₁ a₂ b₁ b₂ heq
  have hr : (φ (a₁,b₁)).1 = (φ (a₂,b₂)).1 ∧ (φ (a₁,b₁)).2 = (φ (a₂,b₂)).2 := h heq
  exact Prod.mk.inj (φ.injective (Prod.ext hr.1 hr.2))

def entriesArePositiveCubes (m : Matrix3) := ∀ i j, ∃ n : ℕ, 0 < n ∧ m i j = n^3

theorem cubes_relabel (φ : Cell ≃ Cell) {m : Matrix3} (h : entriesArePositiveCubes m) :
    entriesArePositiveCubes (relabel φ m) := fun i j => h (φ (i,j)).1 (φ (i,j)).2

def finLines (m : Matrix3) := ∃ t : ℕ, (∀ i, ∑ j, m i j=t) ∧ (∀ j, ∑ i, m i j=t)

theorem finLines_iff (m : Matrix3) : finLines m ↔ (gridOf m).semiMagic := by
  constructor
  · rintro ⟨t,hr,hc⟩
    simp only [Fin.sum_univ_three] at hr hc
    exact ⟨t,hr 0,hr 1,hr 2,hc 0,hc 1,hc 2⟩
  · rintro ⟨t,h₀,h₁,h₂,k₀,k₁,k₂⟩
    refine ⟨t,?_,?_⟩
    · intro i; fin_cases i <;> simp only [Fin.sum_univ_three] <;> assumption
    · intro j; fin_cases j <;> simp only [Fin.sum_univ_three] <;> assumption

theorem relabel_lines_iff (m : Matrix3) :
    finLines (relabel cellPermutation m) ↔ (gridOf m).additive := by
  rw [finLines_iff]
  exact coordinate_equivalence (gridOf m)

def additiveCubeGridExists : Prop := ∃ m : Matrix3,
  m.Injective2 ∧ entriesArePositiveCubes m ∧ (gridOf m).additive

/-- The left-hand proposition below is copied verbatim from the pinned target. -/
theorem explicit_iff_additive :
    (∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
       m.Injective2 ∧
       (∀ i j, ∃ n : ℕ, 0 < n ∧ m i j = n ^ 3) ∧
       (∀ i, ∑ j, m i j = t) ∧
       (∀ j, ∑ i, m i j = t)) ↔ additiveCubeGridExists := by
  constructor
  · rintro ⟨m,t,hi,hp,hr,hc⟩
    let n := relabel cellPermutation.symm m
    refine ⟨n,injective_relabel _ hi,cubes_relabel _ hp,(relabel_lines_iff n).mp ?_⟩
    change finLines (relabel cellPermutation (relabel cellPermutation.symm m))
    rw [cancel_relabel]
    exact ⟨t,hr,hc⟩
  · rintro ⟨m,hi,hp,ha⟩
    obtain ⟨t,hr,hc⟩ := (relabel_lines_iff m).mpr ha
    exact ⟨relabel cellPermutation m,t,injective_relabel _ hi,cubes_relabel _ hp,hr,hc⟩

#print axioms explicit_iff_additive
end CubeGridResearch
