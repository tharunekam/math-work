import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Staged, not native verified. Jet incidence in graph coordinates:
after selecting affine immersion coordinates as local parameters,
the pivot derivative block is the identity. No matrix inverse in the
coefficient parametrization. -/
namespace W863JetGraph
open scoped BigOperators

abbrev Coeff (d m : ℕ) := ℂ × (Fin d → ℂ) × (Fin m → ℂ)

def pivotSlope {d m : ℕ} (D : Fin d → Fin m → ℂ)
    (b : Fin m → ℂ) : Fin d → ℂ :=
  fun l => -(∑ i, b i * D l i)

def jetParam {d m : ℕ} (z : Fin d → ℂ) (f : Fin m → ℂ)
    (D : Fin d → Fin m → ℂ) (b : Fin m → ℂ) : Coeff d m :=
  (-( (∑ l, pivotSlope D b l * z l) + (∑ i, b i * f i)),
    pivotSlope D b, b)

def SingularJet {d m : ℕ} (z : Fin d → ℂ) (f : Fin m → ℂ)
    (D : Fin d → Fin m → ℂ) (a : Coeff d m) : Prop :=
  a.1 + (∑ l, a.2.1 l * z l) + (∑ i, a.2.2 i * f i) = 0 ∧
    ∀ l, a.2.1 l + (∑ i, a.2.2 i * D l i) = 0

theorem jetParam_singular {d m : ℕ} (z : Fin d → ℂ) (f : Fin m → ℂ)
    (D : Fin d → Fin m → ℂ) (b : Fin m → ℂ) :
    SingularJet z f D (jetParam z f D b) := by
  constructor
  · dsimp [jetParam]
    ring
  · intro l
    simp [jetParam, pivotSlope]

theorem jetParam_factor {d m : ℕ} (z : Fin d → ℂ) (f : Fin m → ℂ)
    (D : Fin d → Fin m → ℂ) (a : Coeff d m)
    (ha : SingularJet z f D a) :
    jetParam z f D a.2.2 = a := by
  rcases a with ⟨c, v, b⟩
  rcases ha with ⟨h0, hd⟩
  change c + (∑ l, v l * z l) + (∑ i, b i * f i) = 0 at h0
  change ∀ l, v l + (∑ i, b i * D l i) = 0 at hd
  have hv : pivotSlope D b = v := by
    funext l
    change -(∑ i, b i * D l i) = v l
    have hh := hd l
    linear_combination -hh
  have hc : c = -((∑ l, v l * z l) + (∑ i, b i * f i)) := by
    linear_combination h0
  change jetParam z f D b = (c, v, b)
  unfold jetParam
  rw [hv, ← hc]

theorem singularJet_iff_exists {d m : ℕ} (z : Fin d → ℂ) (f : Fin m → ℂ)
    (D : Fin d → Fin m → ℂ) (a : Coeff d m) :
    SingularJet z f D a ↔ ∃ b, jetParam z f D b = a := by
  constructor
  · intro ha
    exact ⟨a.2.2, jetParam_factor z f D a ha⟩
  · rintro ⟨b, rfl⟩
    exact jetParam_singular z f D b

end W863JetGraph
