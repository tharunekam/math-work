import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A reciprocal sequence of finite obstructions controls a removal threshold
at every sufficiently small positive tolerance. -/

namespace W390GeneralQuartic

open Filter Topology

/-- The edit density and forbidden-set density of the obstruction. -/
noncomputable def edit (A B C r : ℝ) : ℝ := 6 * A * r / (B + C*r)^3

noncomputable def bad (B C D r : ℝ) : ℝ := 24 * D * r^4 / (B + C*r)^4

private noncomputable def adjacent (A B C D r : ℝ) : ℝ :=
  D * (B + (B+C)*r)^12 / (54 * A^4 * (B+C*r)^4 * (1+r)^8)

private theorem adjacent_zero (A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) :
    adjacent A B C D 0 = D * B^8 / (54*A^4) := by
  simp only [adjacent, mul_zero, add_zero, one_pow, mul_one]
  field [hA.ne', hB.ne']

private theorem adjacent_formula (A B C D r : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hr : 0 < r) :
    bad B C D r / (edit A B C (r/(1+r)))^4 = adjacent A B C D r := by
  let U := B + (B+C)*r
  let Z := 1+r
  have hU : 0 < U := by dsimp [U]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have align : B+C*(r/Z) = U/Z := by
    apply (eq_div_iff hZ.ne').mpr
    have hrZ := div_mul_cancel₀ r hZ.ne'
    calc
      (B+C*(r/Z))*Z = B*Z+C*((r/Z)*Z) := by ring
      _ = U := by rw [hrZ]; dsimp [U, Z]; ring
  have hedit : edit A B C (r/Z) = (6*A*r*Z^2)/U^3 := by
    unfold edit
    rw [align, div_pow]
    field [hU.ne', hZ.ne']
  change bad B C D r / (edit A B C (r/Z))^4 = D*U^12/(54*A^4*(B+C*r)^4*Z^8)
  rw [hedit]
  unfold bad
  have hS : 0 < B+C*r := by positivity
  generalize hSdef : B+C*r = S at hS ⊢
  field [hA.ne', hr.ne', hU.ne', hZ.ne', hS.ne']

private theorem first_crossing (f : ℕ → ℝ) (lim : Tendsto f atTop (𝓝 0))
    (M : ℕ) (η : ℝ) (hη : 0 < η) (hsmall : η < f M) :
    ∃ m : ℕ, M ≤ m ∧ η < f m ∧ f (m+1) ≤ η := by
  classical
  have ev : ∀ᶠ j : ℕ in atTop, f j < η := lim (Iio_mem_nhds hη)
  have someJ : ∃ j : ℕ, M ≤ j ∧ f j ≤ η :=
    ((eventually_ge_atTop M).and (ev.mono (fun _ h => h.le))).exists
  let Q := Nat.find someJ
  obtain ⟨hMQ, hQ⟩ : M ≤ Q ∧ f Q ≤ η := Nat.find_spec someJ
  have hne : Q ≠ M := by
    intro he
    rw [he] at hQ
    exact (not_le_of_gt hsmall) hQ
  let m := Q-1
  have hmm : m+1 = Q := by dsimp [m]; omega
  have hMm : M ≤ m := by omega
  have hno : ¬ (M ≤ m ∧ f m ≤ η) := Nat.find_min someJ (show m < Q by omega)
  exact ⟨m, hMm, lt_of_not_ge (fun h => hno ⟨hMm, h⟩), by simpa only [hmm] using hQ⟩

/-- Uniform right-hand quartic estimate from all sufficiently large integer
reciprocal scales. The relation `Valid` can vary arbitrarily with the tolerance. -/
theorem quartic_threshold (A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (m₀ : ℕ) (Valid : ℝ → ℝ → Prop)
    (profile : ∀ m : ℕ, m₀ ≤ m → ∀ η δ : ℝ, 0 < η → 0 ≤ δ → Valid η δ →
      η < edit A B C (m : ℝ)⁻¹ → δ ≤ bad B C D (m : ℝ)⁻¹) :
    ∀ ε > (0 : ℝ), ∃ radius : ℝ, 0 < radius ∧ ∀ η δ : ℝ, 0 < η → η < radius →
      0 ≤ δ → Valid η δ → δ / η^4 < D*B^8/(54*A^4) + ε := by
  intro ε hε
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have editCont : ContinuousAt (edit A B C) 0 := by
    unfold edit
    fun_prop (disch := simp [hB.ne'])
  have editLim : Tendsto (fun m : ℕ => edit A B C (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, edit, mul_zero, add_zero, zero_div] using
      editCont.tendsto.comp hinv
  have adjCont : ContinuousAt (adjacent A B C D) 0 := by
    unfold adjacent
    fun_prop (disch := norm_num [hA.ne', hB.ne'])
  have adjLim : Tendsto (fun m : ℕ => adjacent A B C D (m : ℝ)⁻¹) atTop
      (𝓝 (D*B^8/(54*A^4))) := by
    simpa only [Function.comp_def, adjacent_zero A B C D hA hB] using adjCont.tendsto.comp hinv
  have ev : ∀ᶠ m : ℕ in atTop, adjacent A B C D (m : ℝ)⁻¹ < D*B^8/(54*A^4)+ε :=
    adjLim (Iio_mem_nhds (by linarith : D*B^8/(54*A^4) < D*B^8/(54*A^4)+ε))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ev
  let M := max M₀ m₀ + 1
  have h0 : m₀ ≤ M := by dsimp [M]; omega
  have h1 : M₀ ≤ M := by dsimp [M]; omega
  have hM : 0 < M := by dsimp [M]; omega
  have hmR : 0 < (M : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hM)
  refine ⟨edit A B C (M : ℝ)⁻¹, by unfold edit; positivity, ?_⟩
  intro η δ hη hsmall hδ hvalid
  obtain ⟨m, hMm, hlo, hhi⟩ := first_crossing _ editLim M η hη hsmall
  have hm : (0 : ℝ) < m := by exact_mod_cast hM.trans_le hMm
  have hr : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm
  have hstep : ((m+1 : ℕ) : ℝ)⁻¹ = (m : ℝ)⁻¹ / (1+(m : ℝ)⁻¹) := by
    rw [Nat.cast_add, Nat.cast_one]
    field (disch := positivity)
  rw [hstep] at hhi
  have he : 0 < edit A B C ((m : ℝ)⁻¹ / (1+(m : ℝ)⁻¹)) := by unfold edit; positivity
  have hb : 0 ≤ bad B C D (m : ℝ)⁻¹ := by unfold bad; positivity
  have raw := profile m (h0.trans hMm) η δ hη hδ hvalid hlo
  calc
    δ/η^4 ≤ bad B C D (m : ℝ)⁻¹/η^4 := div_le_div_of_nonneg_right raw (by positivity)
    _ ≤ bad B C D (m : ℝ)⁻¹/(edit A B C ((m : ℝ)⁻¹/(1+(m : ℝ)⁻¹)))^4 :=
      div_le_div_of_nonneg_left hb (pow_pos he 4) (pow_le_pow_left₀ he.le hhi 4)
    _ = adjacent A B C D (m : ℝ)⁻¹ := adjacent_formula A B C D _ hA hB hC hr
    _ < _ := hM₀ m (h1.trans hMm)

end W390GeneralQuartic
