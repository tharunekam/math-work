import CubeMass
import Window

namespace E138Regularity

def order (k : ℕ) := max 2 (if Odd k then k-2 else k-1)

noncomputable def tolerance (k : ℕ) : ℝ :=
  1 / (4096 * ((k+1 : ℕ) : ℝ)^3 * (2:ℝ)^k)

noncomputable def balanced (χ : ℕ → Fin 2) (M t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ M then (if χ t = 0 then 1 else 0) - density χ M else 0

noncomputable def cyclicMass (s P M : ℕ) (χ : ℕ → Fin 2) : ℝ :=
  ∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
    ∏ J : Finset (Fin s), balanced χ M (x + ∑ i ∈ J, h i).val

def Good (k : ℕ) (χ : ℕ → Fin 2) (M : ℕ) : Prop :=
  ∃ P : ℕ, (P+1).Prime ∧ 2*M < P+1 ∧ P+1 ≤ 4*M ∧
    1024*k*2^k ≤ P+1 ∧
    cyclicMass (order k) P M χ < ((P+1:ℕ):ℝ)^(order k+1) * tolerance k^(2^order k)

theorem mass_eq (s P M : ℕ) (χ : ℕ → Fin 2) (hp : 2*M < P+1) :
    cyclicMass s P M χ = integerCubeMass s M (balanced χ M) := by
  apply cyclic_eq_integer_mass hp
  intro t ht
  simp [balanced,show ¬t≤M by omega]

end E138Regularity
