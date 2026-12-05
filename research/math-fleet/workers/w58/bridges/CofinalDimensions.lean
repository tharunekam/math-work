import OMAReductions.R_Erdos86_erdos_86_R1

/-!
# One finite dimension per precision suffices for Erdős 86

The canonical facet-averaging argument propagates any uniform upper bound at
a positive dimension to every larger dimension. Choosing the finite bound at
half the requested precision gives the strict gap needed by the root.
-/

open Filter SimpleGraph

namespace MathFleet.W58.CofinalDimensions

def DensityBound (δ : ℝ) (m : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin m → Bool), G ≤ hypercube m → ¬cycleGraph 4 ⊑ G →
    2 * (G.edgeSet.ncard : ℝ) ≤ (1 / 2 + δ) * m * 2 ^ m

theorem root_of_one_dimension
    (finiteBound : ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ DensityBound δ m) :
    type_of% @Erdos86.erdos_86 := by
  intro ε he
  obtain ⟨m, hm, cap⟩ := finiteBound (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop m] with n hn G hg hG
  by_contra free
  have bd := OMA.R_Erdos86_erdos_86_R1.face_averaging
    m hm (1 / 2 + ε / 2) cap n hn G hg free
  have hn' : 0 < n := lt_of_lt_of_le hm hn
  have p : (2 : ℝ)^n = 2 * (2 : ℝ)^(n-1) := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
    ring
  rw [p] at bd
  have pos : 0 < ε * (n : ℝ) * (2 : ℝ)^(n-1) := by positivity
  nlinarith only [bd, hG, pos]

theorem root_of_cofinal_bounds
    (cofinal : ∀ δ : ℝ, 0 < δ → ∃ᶠ m : ℕ in atTop, DensityBound δ m) :
    type_of% @Erdos86.erdos_86 := by
  apply root_of_one_dimension
  intro δ hδ
  obtain ⟨m, hm, h⟩ := frequently_atTop.mp (cofinal δ hδ) 1
  exact ⟨m, hm, h⟩

end MathFleet.W58.CofinalDimensions

#print axioms MathFleet.W58.CofinalDimensions.root_of_one_dimension
#print axioms MathFleet.W58.CofinalDimensions.root_of_cofinal_bounds
