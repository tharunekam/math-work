import Mathlib

namespace FleetHelpers.SevenSourceMass

theorem quadratic_tilt {g d s : ℝ} (hg : 0 < g) :
    d*s - d^2/(4*g) ≤ g*s^2 := by
  have h : d*s - g*s^2 ≤ d^2/(4*g) := by
    apply (le_div_iff₀ (show 0 < 4*g by positivity)).2
    nlinarith only [sq_nonneg (2*g*s-d)]
  linarith

theorem scalar_prefix {q v : ℝ} (hq : 0 ≤ q) :
    q-q^2/12 ≤ 3*(max (1-v) 0)^2+q*v := by
  by_cases h : v ≤ 1
  · rw [max_eq_left (by linarith)]
    nlinarith only [sq_nonneg (6*(1-v)-q)]
  · rw [max_eq_right (by linarith)]
    nlinarith only [mul_nonneg hq (show 0 ≤ v-1 by linarith), sq_nonneg q]

theorem mass_union {core fromSources sourceMass aSources bSources : ℝ}
    (hCore : core ≤ 1) (hFrom : fromSources ≤ aSources)
    (hSource : sourceMass ≤ bSources) :
    core+fromSources+sourceMass ≤ 1+aSources+bSources := by linarith

noncomputable def tilted (k d t : ℝ) : ℝ :=
  k/2-k^2/36 + d*(1-k/12)-d^2*(1/12+t/(4*(k/2-k^2/12)))

theorem tilted_antitone {k d x y : ℝ} (hk : 0 < k/2-k^2/12) (hxy : x ≤ y) :
    tilted k d y ≤ tilted k d x := by
  have hdiv : x/(4*(k/2-k^2/12)) ≤ y/(4*(k/2-k^2/12)) :=
    div_le_div_of_nonneg_right hxy (by positivity)
  dsimp [tilted]
  nlinarith only [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hdiv)]

noncomputable def bilateral (k p d w n m t : ℝ) : ℝ :=
  tilted k d t - w^2*n*k*(k/2+d)/(4*(p-(1-w)*k)) -
    (1-w)^2*m*k*(k/2+d)/(4*(p-w*k))

theorem seven_sources_exact :
    bilateral (15/4) 8 (1/20) (5/8) 3 4 8 =
      (11122423147:ℝ)/10999008000 := by norm_num [bilateral, tilted]

theorem seven_sources_strict :
    1 < bilateral (15/4) 8 (1/20) (5/8) 3 4 8 := by
  rw [seven_sources_exact]
  norm_num

end FleetHelpers.SevenSourceMass
