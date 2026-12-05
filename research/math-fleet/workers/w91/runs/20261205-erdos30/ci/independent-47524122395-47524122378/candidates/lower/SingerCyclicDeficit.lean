import SingerUniformFourier

/-! Support and expected shortfall of the ordered cyclic gap laws. -/

open MeasureTheory Set
open scoped BigOperators

namespace W91.SingerCyclicDeficit

open W91.SingerCyclicLags W91.SingerSmoothedLags W91.SingerUniformFourier

variable {k M : ℕ} [NeZero k] [NeZero M]

noncomputable def rawGap (p : ZMod k → ZMod M) (i : ZMod k) : ℝ :=
  ((k:ℝ)/M)*(distance p i 1:ℝ)

noncomputable def gapCost (p : ZMod k → ZMod M) (i : ZMod k) : ℝ :=
  max (1/2-rawGap p i) 0

noncomputable def totalCost (p : ZMod k → ZMod M) (i : ZMod k) (j : ℕ) : ℝ :=
  ∑ h ∈ Finset.range j, gapCost p (i+(h:ZMod k))

/-- This one parameter is shared by every lag in the transport bound. -/
noncomputable def oneGapDeficit (p : ZMod k → ZMod M) : ℝ :=
  ∫ x, max (1/2-x) 0*lagDensity p 1 x

private theorem scaled_sum {p : ZMod k → ZMod M} (hp : ordered p)
    (i : ZMod k) (j : ℕ) (hj : j < k) :
    ((k:ℝ)/M)*(distance p i j:ℝ)=∑ h ∈ Finset.range j, rawGap p (i+(h:ZMod k)) := by
  simp only [distance_eq_sum_gaps hp i j hj,Nat.cast_sum,Finset.mul_sum,rawGap]

/-- Both endpoint conventions are retained, including for adjacent cells. -/
theorem lag_cell_bounds {p : ZMod k → ZMod M} (hp : ordered p) (hk : 1 < k)
    (G : ℝ) (hG : ∀ i, rawGap p i ≤ G) (i : ZMod k) (j : ℕ) (hj : j < k)
    {x : ℝ} (hx : x ∈ cell ((k:ℝ)/M) (distance p i j)) :
    x ∈ Ioc ((j:ℝ)*((k:ℝ)/M)-((k:ℝ)/M)/2) ((j:ℝ)*G+((k:ℝ)/M)/2) := by
  let s : ℝ := (k:ℝ)/M
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hmin (u : ZMod k) : s ≤ rawGap p u := by
    have hn : 1 ≤ distance p u 1 := (distance_bounds hp u (by decide) hk).1
    have hr : (1:ℝ) ≤ (distance p u 1:ℝ) := by exact_mod_cast hn
    change s ≤ s*(distance p u 1:ℝ)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hs
  have h₁ := Finset.sum_le_sum (s := Finset.range j) (fun h _ => hmin (i+(h:ZMod k)))
  have h₂ := Finset.sum_le_sum (s := Finset.range j) (fun h _ => hG (i+(h:ZMod k)))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁ h₂
  rw [← scaled_sum hp i j hj] at h₁ h₂
  change s*((distance p i j:ℝ)-1/2)<x ∧ x≤s*((distance p i j:ℝ)+1/2) at hx
  change (j:ℝ)*s-s/2<x ∧ x≤(j:ℝ)*G+s/2
  change (j:ℝ)*s≤s*(distance p i j:ℝ) at h₁
  change s*(distance p i j:ℝ)≤(j:ℝ)*G at h₂
  constructor
  · linarith [hx.1]
  · linarith [hx.2]

/-- The entire density vanishes off the same interval as its constituent cells. -/
theorem lagDensity_zero_outside {p : ZMod k → ZMod M} (hp : ordered p) (hk : 1 < k)
    (G : ℝ) (hG : ∀ i, rawGap p i ≤ G) (j : ℕ) (hj : j < k) (x : ℝ)
    (hx : x ∉ Ioc ((j:ℝ)*((k:ℝ)/M)-((k:ℝ)/M)/2) ((j:ℝ)*G+((k:ℝ)/M)/2)) :
    lagDensity p j x=0 := by
  change (∑ i : ZMod k, box ((k:ℝ)/M) ((M:ℝ)/(k:ℝ)^2) (distance p i j) x)=0
  exact Finset.sum_eq_zero (fun i _ =>
    Set.indicator_of_notMem (fun h => hx (lag_cell_bounds hp hk G hG i j hj h)) _)

/-- Pointwise budget on each actual cell. Smoothing uses a single additive
noise displacement, so the loss H occurs just once. -/
theorem cell_lower_with_cost {p : ZMod k → ZMod M} (hp : ordered p) (i : ZMod k)
    (j : ℕ) (hj : j < k) {H x : ℝ} (hH : ((k:ℝ)/M)/2 ≤ H)
    (hx : x ∈ cell ((k:ℝ)/M) (distance p i j)) :
    (j:ℝ)/2-H ≤ x+totalCost p i j := by
  have hpoint (u : ZMod k) : (1/2:ℝ) ≤ rawGap p u+gapCost p u := by
    unfold gapCost
    linarith [le_max_left (1/2-rawGap p u) 0]
  have hsum := Finset.sum_le_sum (s := Finset.range j) (fun h _ => hpoint (i+(h:ZMod k)))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
  rw [← scaled_sum hp i j hj] at hsum
  have hleft : ((k:ℝ)/M)*((distance p i j:ℝ)-1/2)<x := hx.1
  unfold totalCost
  linarith

private theorem centered_hinge (s a c : ℝ) (hs : 0 ≤ s) :
    s*max (c-a) 0 ≤ ∫ u in -(s/2)..s/2, max (c-(a+u)) 0 := by
  have hab : -(s/2) ≤ s/2 := by linarith
  have hraw : (∫ u in -(s/2)..s/2, (c-a)-u)=s*(c-a) := by
    calc
      _ = (∫ u in -(s/2)..s/2, (c-a : ℝ)) - (∫ u in -(s/2)..s/2, u) :=
        intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, integral_id]
        ring
  by_cases h : 0 ≤ c-a
  · rw [max_eq_left h,← hraw]
    have h₁ : Continuous (fun u : ℝ => (c-a)-u) := continuous_const.sub continuous_id
    have h₂ : Continuous (fun u : ℝ => max (c-(a+u)) 0) := by fun_prop
    apply intervalIntegral.integral_mono_on hab (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    intro u _
    linarith [le_max_left (c-(a+u)) 0]
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h)),mul_zero]
    exact intervalIntegral.integral_nonneg hab (fun u _ => le_max_right _ _)

/-- A raw gap has no greater expected shortfall than the smoothed one-gap law. -/
theorem raw_cost_le_deficit (p : ZMod k → ZMod M) :
    (1/(k:ℝ))*(∑ i : ZMod k, gapCost p i) ≤ oneGapDeficit p := by
  let s : ℝ := (k:ℝ)/M
  let w : ℝ := (M:ℝ)/(k:ℝ)^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hk : (k:ℝ)≠0 := by exact_mod_cast (NeZero.ne k)
  have hM : (M:ℝ)≠0 := by exact_mod_cast (NeZero.ne M)
  have hnorm : w*s=1/(k:ℝ) := by dsimp [s,w]; field [hk,hM]
  have hc : Continuous (fun x : ℝ => max (1/2-x) 0) := by fun_prop
  have hI (i : ZMod k) : IntegrableOn (fun x : ℝ => max (1/2-x) 0)
      (cell s (distance p i 1)) := hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change _ ≤ ∫ x, max (1/2-x) 0*density (fun i => distance p i 1) s w x
  rw [density_test (fun i => distance p i 1) (fun x : ℝ => max (1/2-x) 0) s w hs hI]
  calc
    _ = w*∑ i : ZMod k, s*gapCost p i := by rw [← Finset.mul_sum,← mul_assoc,hnorm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => centered_hinge s (rawGap p i) (1/2) hs)) hw

/-- Stationarity converts the total cost along j consecutive gaps to j times
the same one-gap expectation. -/
theorem mean_total_cost_le (p : ZMod k → ZMod M) (j : ℕ) :
    (1/(k:ℝ))*(∑ i : ZMod k, totalCost p i j) ≤ (j:ℝ)*oneGapDeficit p := by
  have hrot (h : ℕ) : (∑ i : ZMod k, gapCost p (i+(h:ZMod k)))=∑ i : ZMod k, gapCost p i :=
    Equiv.sum_comp (Equiv.addRight (h:ZMod k)) (gapCost p)
  have hsum : (∑ i : ZMod k, totalCost p i j)=(j:ℝ)*∑ i : ZMod k, gapCost p i := by
    unfold totalCost
    rw [Finset.sum_comm]
    simp_rw [hrot]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  calc
    _ = (j:ℝ)*((1/(k:ℝ))*(∑ i : ZMod k, gapCost p i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (raw_cost_le_deficit p) (by positivity)

private theorem lag_test_le (p : ZMod k → ZMod M) (j : ℕ) (g : ℝ → ℝ) (B : ZMod k → ℝ)
    (hi : ∀ i, IntegrableOn g (cell ((k:ℝ)/M) (distance p i j)))
    (hb : ∀ i x, x ∈ cell ((k:ℝ)/M) (distance p i j) → g x ≤ B i) :
    (∫ x, g x*lagDensity p j x) ≤ (1/(k:ℝ))*∑ i : ZMod k, B i := by
  let s : ℝ := (k:ℝ)/M
  let w : ℝ := (M:ℝ)/(k:ℝ)^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hk : (k:ℝ)≠0 := by exact_mod_cast (NeZero.ne k)
  have hM : (M:ℝ)≠0 := by exact_mod_cast (NeZero.ne M)
  have hnorm : w*s=1/(k:ℝ) := by dsimp [s,w]; field [hk,hM]
  have each (i : ZMod k) :
      (∫ u in -(s/2)..s/2, g (s*(distance p i j:ℝ)+u)) ≤ s*B i := by
    let n : ℝ := (distance p i j:ℝ)
    have he : s*(n-1/2) ≤ s*(n+1/2) := mul_le_mul_of_nonneg_left (by linarith) hs
    change (∫ u in -(s/2)..s/2, g (s*n+u)) ≤ s*B i
    rw [intervalIntegral.integral_comp_add_left g (s*n),
      show s*n+ -(s/2)=s*(n-1/2) by ring,show s*n+s/2=s*(n+1/2) by ring]
    have hconst : IntegrableOn (fun _ : ℝ => B i) (cell s (distance p i j)) :=
      continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc
      _ = ∫ x in cell s (distance p i j), g x := intervalIntegral.integral_of_le he
      _ ≤ ∫ _ in cell s (distance p i j), B i :=
        setIntegral_mono_on (hi i) hconst measurableSet_Ioc (hb i)
      _ = s*B i := by
        change (∫ _ in Ioc (s*(n-1/2)) (s*(n+1/2)), B i)=s*B i
        rw [← intervalIntegral.integral_of_le he,intervalIntegral.integral_const,smul_eq_mul]
        ring
  change (∫ x, g x*density (fun i => distance p i j) s w x) ≤ _
  rw [density_test (fun i => distance p i j) g s w hs hi]
  calc
    _ ≤ w*∑ i : ZMod k, s*B i := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => each i)) hw
    _ = _ := by rw [← Finset.mul_sum,← mul_assoc,hnorm]

/-- The two bounds concern the actual smoothed density.  The tail includes
its endpoint c.  Only the uniform choice of anchor is used in the cost budget. -/
theorem short_lag_integrals {p : ZMod k → ZMod M} (hp : ordered p) (j : ℕ)
    (hj₀ : 0 < j) (hj : j < k) {H c : ℝ} (hH : ((k:ℝ)/M)/2 ≤ H)
    (hc : 0 ≤ c) (hcA : c < (j:ℝ)/2-H) :
    (∫ x in Iic c, lagDensity p j x) ≤ ((j:ℝ)*oneGapDeficit p)/((j:ℝ)/2-H-c) ∧
      (∫ x, max (c-x) 0*lagDensity p j x) ≤ (c/((j:ℝ)/2-H))*((j:ℝ)*oneGapDeficit p) := by
  let A : ℝ := (j:ℝ)/2-H
  let s : ℝ := (k:ℝ)/M
  let C (i : ZMod k) : ℝ := totalCost p i j
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hA : 0 < A := hc.trans_lt hcA
  have hden : 0 < A-c := sub_pos.mpr hcA
  have hC (i : ZMod k) : 0 ≤ C i :=
    Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hmean : (1/(k:ℝ))*(∑ i : ZMod k, C i) ≤ (j:ℝ)*oneGapDeficit p := mean_total_cost_le p j
  have hlow (i : ZMod k) (x : ℝ) (hx : x ∈ cell s (distance p i j)) : A ≤ x+C i :=
    cell_lower_with_cost hp i j hj hH hx
  constructor
  · let g : ℝ → ℝ := (Iic c).indicator (fun _ => 1)
    have hi (i : ZMod k) : IntegrableOn g (cell s (distance p i j)) := by
      have hu : IntegrableOn (fun _ : ℝ => (1:ℝ)) (cell s (distance p i j)) :=
        continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      exact hu.indicator measurableSet_Iic
    have hb (i : ZMod k) (x : ℝ) (hx : x ∈ cell s (distance p i j)) :
        g x ≤ (1/(A-c))*C i := by
      by_cases h : x ∈ Iic c
      · have hx' : x ≤ c := h
        rw [show g x=1 from Set.indicator_of_mem h _,show (1/(A-c))*C i=C i/(A-c) by ring]
        apply (le_div_iff₀ hden).mpr
        linarith [hlow i x hx]
      · rw [show g x=0 from Set.indicator_of_notMem h _]
        exact mul_nonneg (one_div_nonneg.mpr hden.le) (hC i)
    calc
      _ = ∫ x, (Iic c).indicator (lagDensity p j) x := (integral_indicator measurableSet_Iic).symm
      _ = ∫ x, g x*lagDensity p j x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by
          by_cases h : x ∈ Iic c <;> simp [g,h])
      _ ≤ (1/(k:ℝ))*(∑ i : ZMod k, (1/(A-c))*C i) := lag_test_le p j g _ hi hb
      _ = ((1/(k:ℝ))*(∑ i : ZMod k, C i))/(A-c) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hmean hden.le
  · let g : ℝ → ℝ := fun x => max (c-x) 0
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hi (i : ZMod k) : IntegrableOn g (cell s (distance p i j)) :=
      hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hb (i : ZMod k) (x : ℝ) (hx : x ∈ cell s (distance p i j)) :
        g x ≤ (c/A)*C i := by
      have hn : 1 ≤ distance p i j := (distance_bounds hp i hj₀ hj).1
      have hn' : (1:ℝ) ≤ (distance p i j:ℝ) := by exact_mod_cast hn
      have hstart : 0 ≤ s*((distance p i j:ℝ)-1/2) := mul_nonneg hs (by linarith)
      have hx₀ : 0 ≤ x := hstart.trans hx.1.le
      have hC₀ := hC i
      calc
        g x ≤ (c*C i)/A := by
          apply max_le
          · apply (le_div_iff₀ hA).mpr
            nlinarith [mul_nonneg (sub_nonneg.mpr hcA.le) hx₀,
              mul_le_mul_of_nonneg_left (hlow i x hx) hc]
          · exact div_nonneg (mul_nonneg hc hC₀) hA.le
        _ = _ := by ring
    calc
      _ ≤ (1/(k:ℝ))*(∑ i : ZMod k, (c/A)*C i) := lag_test_le p j g _ hi hb
      _ = (c/A)*((1/(k:ℝ))*(∑ i : ZMod k, C i)) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean (div_nonneg hc hA.le)

end W91.SingerCyclicDeficit
