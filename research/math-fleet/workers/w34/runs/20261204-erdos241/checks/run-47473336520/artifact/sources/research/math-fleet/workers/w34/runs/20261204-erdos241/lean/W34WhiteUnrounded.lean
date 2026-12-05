import W34CanonicalWhite

/-! # The unrounded unconditional coefficient in the canonical White certificate

This uses the spline, integer checks and transfer lemmas of the upstream
Erdős 241 White proof. The numerical change retains the final rational value
before its rounding to the published theorem's literal constant.
-/

namespace W34WhiteUnrounded

open OMA.White241 OMA.WhiteBridge241 MeasureTheory Filter
open scoped Convolution Real Asymptotics

noncomputable section

private instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def gamma : ℝ := 1/2+1/(2*(556390084658761768820/(295147905179352825856:ℝ))^3)

theorem gamma_interval : (0.574636449933:ℝ) < gamma ∧ gamma < (0.574636449934:ℝ) := by
  norm_num [gamma]

private theorem periodic_amplitude (n k : ℕ) : modeAmp (n+k*(2*M)) = modeAmp n := by
  have he : (J.map (fun z => (z.2:ℝ)*Real.cos (Real.pi*((n+k*(2*M):ℕ):ℝ)*z.1/M))) =
      J.map (fun z => (z.2:ℝ)*Real.cos (Real.pi*(n:ℝ)*z.1/M)) := by
    apply List.map_congr_left
    intro z _
    rw [OMA.WhiteFold241.cos_add_period (by decide) n k z.1]
  simp only [modeAmp,he]

theorem unrounded_energy {g : ℝ → ℝ} (hg : OMA.Energy241.UnitDensity g)
    (hi : Integrable (g ⋆ g)) (hs : Integrable (fun x => ((g ⋆ g) x)^2)) :
    gamma ≤ ∫ x, ((g ⋆ g) x)^2 := by
  have cert : finiteBound := whole_period_of_checks checked_angles checked_sum
  obtain ⟨U,hU,hzero,hcoef⟩ := OMA.White241.spline
  let B (n : ℕ) := modeAmp n/(n:ℝ)^2
  have hA (n) : 0 ≤ modeAmp n := by unfold modeAmp; positivity
  have hB (n) : 0 ≤ B n := div_nonneg (hA n) (sq_nonneg _)
  have hcoeff (n : ℤ) (hn : n ≠ 0) : ‖fourierCoeff U n‖=B n.natAbs := by
    rw [hcoef n hn]
    simp only [B,modeAmp,div_div,mul_assoc]
  obtain ⟨hsum,hrp,hmass⟩ := OMA.WhiteTail241.period_total (Q:=2*M) (by decide)
    B (fun r => modeAmp (r.val+1)) hB (fun r => hA _) (by
      intro r k
      dsimp only [B]
      rw [periodic_amplitude])
  have hd : 2*(∑' n : ℕ, B (n+1)^(4/3:ℝ)) ≤
      556390084658761768820/(295147905179352825856:ℝ) := by
    have h := hmass.trans cert
    linarith only [h]
  exact OMA.WhiteDual241.normalized U B hU hzero hcoeff hB hsum hrp (by norm_num) hd hg hi hs

theorem upper :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1:ℝ)) ∧ ∀ᶠ N : ℕ in atTop,
      (Erdos241.f N 3:ℝ) ≤ ((2/gamma)^((1:ℝ)/3)+ε N)*(N:ℝ)^((1:ℝ)/3) := by
  exact OMA.Green241.asymptotic_upper (γ:=gamma) (by norm_num [gamma])
    (OMA.B3Energy241.finite_count (fun B f {_} hL hf =>
      OMA.Energy241.transfer B f hL hf (fun _ hg hi hs => unrounded_energy hg hi hs)))

theorem coefficient_bounds : (2/gamma)^((1:ℝ)/3) < (1.515464:ℝ) := by
  have hg : 0 < gamma := by norm_num [gamma]
  have hratio : 0 ≤ 2/gamma := by positivity
  have hcube : ((2/gamma)^((1:ℝ)/3))^3=2/gamma := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (x:=2/gamma) hratio (by decide : 3≠0)
  have hsmall : 2/gamma < (1.515464:ℝ)^3 := by norm_num [gamma]
  by_contra! hh
  have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.515464) hh 3
  linarith only [hsmall,hcube,hh']

end
end W34WhiteUnrounded
