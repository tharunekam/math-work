import WilsonFrobenius
import WilsonQuantizedCells

namespace W9061591.WilsonQuantization
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonGeometry WilsonFreeEnergy Set
open scoped Matrix Matrix.Norms.Frobenius BigOperators

private abbrev Mat (g : GaugeGroup) := Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ

theorem frob_unitary_left {g : GaugeGroup} (a : g.image) (X : Mat g) :
    ‖a.val.val*X‖ = ‖X‖ := by
  let A := a.val.val
  have hu : Aᴴ*A = 1 := a.val.property.1
  have ht : ((A*X)*(A*X)ᴴ).trace = (X*Xᴴ).trace := by
    rw [Matrix.conjTranspose_mul,mul_assoc A X (Xᴴ*Aᴴ),Matrix.trace_mul_comm A (X*(Xᴴ*Aᴴ)),
      mul_assoc X (Xᴴ*Aᴴ) A,mul_assoc Xᴴ Aᴴ A,hu,mul_one]
  have h := Matrix.frobenius_norm_sq_eq_trace (A*X)
  rw [ht,← Matrix.frobenius_norm_sq_eq_trace X] at h
  have hh : ‖A*X‖^2 = ‖X‖^2 := by exact_mod_cast h
  change ‖A*X‖ = ‖X‖
  nlinarith [norm_nonneg (A*X),norm_nonneg X]

theorem frob_unitary_right {g : GaugeGroup} (a : g.image) (X : Mat g) :
    ‖X*a.val.val‖ = ‖X‖ := by
  let A := a.val.val
  have hu : A*Aᴴ = 1 := a.val.property.2
  have ht : ((X*A)*(X*A)ᴴ).trace = (X*Xᴴ).trace := by
    rw [Matrix.conjTranspose_mul,mul_assoc X A (Aᴴ*Xᴴ),←mul_assoc A Aᴴ Xᴴ,hu,one_mul]
  have h := Matrix.frobenius_norm_sq_eq_trace (X*A)
  rw [ht,← Matrix.frobenius_norm_sq_eq_trace X] at h
  have hh : ‖X*A‖^2 = ‖X‖^2 := by exact_mod_cast h
  change ‖X*A‖ = ‖X‖
  nlinarith [norm_nonneg (X*A),norm_nonneg X]

theorem sandwich_dist {g : GaugeGroup} (u v a b : g.image) :
    ‖((u*a)*v).val.val-((u*b)*v).val.val‖ = ‖a.val.val-b.val.val‖ := by
  change ‖u.val.val*a.val.val*v.val.val-u.val.val*b.val.val*v.val.val‖ = _
  rw [← sub_mul,← mul_sub,frob_unitary_right,frob_unitary_left]

theorem cell_frobenius {g : GaugeGroup} {M : ℕ} (hM : 0 < M) {a b : g.image} (eq : code M a = code M b) :
    ‖a.val.val-b.val.val‖ ≤ ((g.n+1 : ℕ):ℝ)*(2/(M:ℝ)) := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin (g.n+1), ∑ _j : Fin (g.n+1), (2/(M:ℝ))^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (entries_close hM eq i j) 2
    _ = _ := by simp; ring

theorem common_cell_frob {g : GaugeGroup} {M : ℕ} (hM : 0 < M)
    (a b c d : g.image) (bc : code M b = code M c) (ad : code M a = code M d) :
    ‖(a*(b*(c⁻¹*d⁻¹))).val.val-1‖ ≤ 4*((g.n+1 : ℕ):ℝ)/(M:ℝ) := by
  let D : ℝ := ((g.n+1 : ℕ):ℝ)
  let X := a*(b*(c⁻¹*d⁻¹))
  let Y := a*d⁻¹
  have one : ‖X.val.val-Y.val.val‖ ≤ D*(2/(M:ℝ)) := by
    simpa [X,Y,mul_assoc] using (sandwich_dist a (c⁻¹*d⁻¹) b c).le.trans (cell_frobenius hM bc)
  have two : ‖Y.val.val-(1 : g.image).val.val‖ ≤ D*(2/(M:ℝ)) := by
    simpa [Y] using (sandwich_dist 1 d⁻¹ a d).le.trans (cell_frobenius hM ad)
  calc
    _ ≤ ‖X.val.val-Y.val.val‖ + ‖Y.val.val-(1:g.image).val.val‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith only [one,two]

theorem common_cell_quadratic {g : GaugeGroup} {M : ℕ} (hM : 0 < M)
    (a b c d : g.image) (bc : code M b = code M c) (ad : code M a = code M d) :
    action (a*(b*(c⁻¹*d⁻¹))) ≤ 8*((g.n+1:ℕ):ℝ)/(M:ℝ)^2 := by
  let D : ℝ := ((g.n+1 : ℕ):ℝ)
  let X := a*(b*(c⁻¹*d⁻¹))
  have hd : 0 < 2*D := by dsimp [D]; positivity
  have hm : 0 < (M:ℝ)^2 := pow_pos (by exact_mod_cast hM) 2
  have sq := pow_le_pow_left₀ (norm_nonneg _) (common_cell_frob hM a b c d bc ad) 2
  rw [frobenius_action,div_pow] at sq
  change 2*D*action X ≤ (4*D)^2/(M:ℝ)^2 at sq
  apply (le_div_iff₀ hm).mpr
  apply (mul_le_mul_iff_right₀ hd).mp
  have bound := (le_div_iff₀ hm).mp sq
  nlinarith only [bound]

theorem haar_frobenius_small_ball (g : GaugeGroup) (haar : MeasureTheory.Measure g.image)
    [MeasureTheory.IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (M : ℕ) (hm : 0 < M) :
    1/(((2*M+1)^(2*(g.n+1)^2) : ℕ) : ℝ) ≤
      haar.real {u : g.image | ‖u.val.val-1‖ ≤ ((g.n+1 : ℕ):ℝ)*(2/(M:ℝ))} := by
  classical
  let T : Set g.image := {u | ‖u.val.val-1‖ ≤ ((g.n+1 : ℕ):ℝ)*(2/(M:ℝ))}
  obtain ⟨c,hc⟩ := heavy_cell haar (code (g := g) M)
  let B : Set g.image := code M ⁻¹' {c}
  have positive : 0 < haar.real B := lt_of_lt_of_le (by positivity) hc
  obtain ⟨a,ha⟩ := MeasureTheory.nonempty_of_measureReal_ne_zero positive.ne'
  have inc : B ⊆ (fun x : g.image => a⁻¹*x) ⁻¹' T := by
    intro b hb
    change code M a = c at ha
    change code M b = c at hb
    change ‖(a⁻¹*b).val.val-1‖ ≤ _
    simpa using (sandwich_dist a⁻¹ 1 b a).le.trans (cell_frobenius hm (hb.trans ha.symm))
  calc
    _ = 1/(Fintype.card (Code g M):ℝ) := by rw [code_card]
    _ ≤ haar.real B := hc
    _ ≤ haar.real ((fun x : g.image => a⁻¹*x) ⁻¹' T) := MeasureTheory.measureReal_mono inc
    _ = _ := congrArg ENNReal.toReal (MeasureTheory.measure_preimage_mul haar a⁻¹ T)

end W9061591.WilsonQuantization
