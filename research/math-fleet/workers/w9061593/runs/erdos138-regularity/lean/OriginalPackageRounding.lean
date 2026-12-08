import TrueGeneratorDensityPowers

namespace E138Regularity.PhysicalProbeSampling

/-- Choose positive integer extraction sizes from ambient-independent
normalized direction, height, and spectral densities. Both the generator
section and the physical package keep at least half their nominal mass. -/
theorem round_original_chart_budgets {X P a b a₀ b₀ Γ Γ₀ d : ℝ}
    (xp : 0<X) (pp : 0<P) (ap : 0<a₀) (bp : 0<b₀) (gp : 0<Γ₀)
    (direction : a₀*X ≤ a) (height : b₀*P ≤ b) (spectral : Γ₀≤Γ) (j : ℕ)
    (dirRoom : 4 ≤ a₀*X) (modelRoom : 2 ≤ trueGeneratorMass Γ₀ (a₀/4) j*X)
    (cellRoom : 2 ≤ (b₀*P)*(a₀*X/2)) :
    let T := ⌈a₀*X/4⌉₊
    let v := ⌊trueGeneratorMass Γ₀ (a₀/4) j*X⌋₊
    let u := ⌊(b₀*P)*(a₀*X/2)⌋₊
    let K := ⌈d*(X*P)⌉₊
    0<T ∧ 0<v ∧ 0<u ∧
    (v:ℝ) ≤ trueGeneratorMass Γ ((T:ℝ)/X) j*X ∧
    d*(X*P) ≤ K ∧ 0≤b ∧ (u:ℝ) ≤ b*(a-T) ∧
    trueGeneratorMass Γ₀ (a₀/4) j*X/2 ≤ v ∧ (b₀*P)*(a₀*X/2)/2 ≤ u := by
  intro T v u K
  have mid : 0 < a₀*X/4 := by positivity
  have modPos : 0 < trueGeneratorMass Γ₀ (a₀/4) j :=
    true_generator_mass_pos gp (by positivity) _
  have tl : a₀*X/4 ≤ T := Nat.le_ceil _
  have tu : (T:ℝ) < a₀*X/4+1 := Nat.ceil_lt_add_one mid.le
  have frac : a₀/4 ≤ (T:ℝ)/X := (le_div_iff₀ xp).mpr (by linarith only [tl])
  have surviving : a₀*X/2 ≤ a-(T:ℝ) := by linarith only [dirRoom,tu,direction]
  have mp : (v:ℝ) ≤ trueGeneratorMass Γ₀ (a₀/4) j*X := Nat.floor_le (by positivity)
  have up : (u:ℝ) ≤ (b₀*P)*(a₀*X/2) := Nat.floor_le (by positivity)
  have bpos : 0≤b := (mul_pos bp pp).le.trans height
  refine ⟨Nat.ceil_pos.mpr mid,Nat.floor_pos.mpr (by linarith only [modelRoom]),
    Nat.floor_pos.mpr (by linarith only [cellRoom]),?_,Nat.le_ceil _,bpos,?_,?_,?_⟩
  · exact mp.trans (mul_le_mul_of_nonneg_right (true_generator_density_mono gp
      (by positivity) spectral frac j) xp.le)
  · exact up.trans (mul_le_mul height surviving (by positivity) bpos)
  · have rr : trueGeneratorMass Γ₀ (a₀/4) j*X < (v:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [rr,modelRoom]
  · have rr : (b₀*P)*(a₀*X/2) < (u:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [rr,cellRoom]

end E138Regularity.PhysicalProbeSampling
