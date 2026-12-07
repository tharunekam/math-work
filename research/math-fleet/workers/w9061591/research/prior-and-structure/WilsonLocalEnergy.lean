import WilsonNormalization

/-!
# A volume-independent bound for one Wilson link

Only six plaquettes can contain a fixed link in four dimensions. This
argument includes collapsed periods, where some of those plaquettes coincide.
-/

namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped BigOperators

private def touching (i : Axis) : Finset Directions :=
  Finset.univ.filter fun d => d.val.1 = i ∨ d.val.2 = i

private theorem touching_card : ∀ i : Axis, (touching i).card = 3 := by decide +kernel

private def cells {l : ℕ+} (e : Site l × Axis) (d : Directions) : Finset (Site l × Directions) :=
  {(e.1,d), (e.1 - Pi.single (if d.val.1 = e.2 then d.val.2 else d.val.1) 1,d)}

def incident {l : ℕ+} (e : Site l × Axis) : Finset (Site l × Directions) :=
  (touching e.2).biUnion (cells e)

theorem incident_card {l : ℕ+} (e : Site l × Axis) : (incident e).card ≤ 6 := by
  classical
  calc
    _ ≤ ∑ d ∈ touching e.2, (cells e d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ touching e.2, 2 := by
      apply Finset.sum_le_sum
      intro d _
      unfold cells
      exact (Finset.card_insert_le _ _).trans (by simp)
    _ = _ := by simp [touching_card]

private theorem corner0a {l : ℕ+} (y : Site l) (d : Directions) :
    (y,d) ∈ incident (y,d.val.1) := by
  apply Finset.mem_biUnion.mpr
  exact ⟨d,by simp [touching],by simp [cells]⟩

private theorem corner0b {l : ℕ+} (y : Site l) (d : Directions) :
    (y,d) ∈ incident (y,d.val.2) := by
  apply Finset.mem_biUnion.mpr
  exact ⟨d,by simp [touching],by simp [cells]⟩

private theorem corner1 {l : ℕ+} (y : Site l) (d : Directions) :
    (y,d) ∈ incident (y+Pi.single d.val.1 1,d.val.2) := by
  apply Finset.mem_biUnion.mpr
  exact ⟨d,by simp [touching],by simp [cells, d.property.ne]⟩

private theorem corner2 {l : ℕ+} (y : Site l) (d : Directions) :
    (y,d) ∈ incident (y+Pi.single d.val.2 1,d.val.1) := by
  apply Finset.mem_biUnion.mpr
  exact ⟨d,by simp [touching],by simp [cells]⟩

theorem unchanged_plaquette {g : GaugeGroup} {l : ℕ+} (e : Site l × Axis)
    (U V : Configuration g l) (agree : ∀ h, h ≠ e → U h = V h)
    (y : Site l) (d : Directions) (outside : (y,d) ∉ incident e) :
    plaquette U y d.val.1 d.val.2 = plaquette V y d.val.1 d.val.2 := by
  have a := agree (y,d.val.1) (fun he => outside (he ▸ corner0a y d))
  have b := agree (y+Pi.single d.val.1 1,d.val.2) (fun he => outside (he ▸ corner1 y d))
  have c := agree (y+Pi.single d.val.2 1,d.val.1) (fun he => outside (he ▸ corner2 y d))
  have f := agree (y,d.val.2) (fun he => outside (he ▸ corner0b y d))
  simp only [plaquette,a,b,c,f]

private noncomputable def term {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (p : Site l × Directions) : ℝ :=
  1 - (plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace.re / ((g.n+1 : ℕ) : ℝ)

theorem energy_oscillation {g : GaugeGroup} {l : ℕ+} (e : Site l × Axis)
    (U V : Configuration g l) (agree : ∀ h, h ≠ e → U h = V h) :
    |wilsonEnergy U - wilsonEnergy V| ≤ 12 := by
  classical
  have hterm (p : Site l × Directions) :
      ‖term U p - term V p‖ ≤ if p ∈ incident e then (2 : ℝ) else 0 := by
    by_cases hp : p ∈ incident e
    · rw [if_pos hp, Real.norm_eq_abs]
      have hu := WilsonNormalization.action_term_bounds (plaquette U p.1 p.2.val.1 p.2.val.2)
      have hv := WilsonNormalization.action_term_bounds (plaquette V p.1 p.2.val.1 p.2.val.2)
      unfold term
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [if_neg hp]
      obtain ⟨y,d⟩ := p
      simp only [term, unchanged_plaquette e U V agree y d hp, sub_self, norm_zero, le_refl]
  have bound : ((incident e).card : ℝ) ≤ 6 := by exact_mod_cast incident_card e
  calc
    _ = ‖∑ p, (term U p - term V p)‖ := by
      rw [Finset.sum_sub_distrib,Real.norm_eq_abs]
      rfl
    _ ≤ ∑ p, ‖term U p - term V p‖ := norm_sum_le _ _
    _ ≤ ∑ p, (if p ∈ incident e then (2 : ℝ) else 0) := Finset.sum_le_sum fun p _ => hterm p
    _ = ((incident e).card : ℝ)*2 := by simp
    _ ≤ _ := by linarith

theorem boltzmann_local_comparison {g : GaugeGroup} {l : ℕ+} (β : ℝ) (e : Site l × Axis)
    (U V : Configuration g l) (agree : ∀ h, h ≠ e → U h = V h) :
    Real.exp (-β * wilsonEnergy U) ≤ Real.exp (12*|β|) * Real.exp (-β * wilsonEnergy V) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := energy_oscillation e U V agree
  have h' : β * (wilsonEnergy V - wilsonEnergy U) ≤ 12*|β| := by
    calc
      _ ≤ |β * (wilsonEnergy V - wilsonEnergy U)| := le_abs_self _
      _ = |β| * |wilsonEnergy U - wilsonEnergy V| := by rw [abs_mul,abs_sub_comm]
      _ ≤ |β| * 12 := mul_le_mul_of_nonneg_left h (abs_nonneg β)
      _ = 12 * |β| := mul_comm _ _
  linarith only [show β * (wilsonEnergy V - wilsonEnergy U) =
    β * wilsonEnergy V - β * wilsonEnergy U by ring, h']

end W9061591.WilsonLocalEnergy
