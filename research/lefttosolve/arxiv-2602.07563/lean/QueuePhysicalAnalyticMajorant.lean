import QueuePhysicalProducts

noncomputable section

namespace WastlundQueueAnalyticMajorant

open WastlundQueueHoldingProducts WastlundQueuePhysicalProducts

/-- A physical holding factor is controlled by the real part of the mark. -/
theorem holding_majorant (a x : ℝ) (u : ℂ) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hx : 0 ≤ x) (hx1 : x < 1) (hu : u.re ≤ x) :
    ‖holding a u‖ ≤ 1/(1-x) := by
  have hax : a*u.re ≤ x := calc
    a*u.re ≤ a*x := mul_le_mul_of_nonneg_left hu h0
    _ ≤ 1*x := mul_le_mul_of_nonneg_right h1 hx
    _ = x := one_mul x
  have hre := Complex.re_le_norm (1-(a:ℂ)*u)
  have he : (1-(a:ℂ)*u).re = 1-a*u.re := by simp
  rw [he] at hre
  have hden : 1-x ≤ ‖1-(a:ℂ)*u‖ := by linarith
  unfold holding
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hx1) hden

/-- Multiply the single holding bounds along a physical event path. -/
theorem product_majorant (xs : List ℝ) (x : ℝ) (u : ℂ)
    (hs : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ 1) (hx : 0 ≤ x) (hx1 : x < 1) (hu : u.re ≤ x) :
    ‖product u xs‖ ≤ (1/(1-x))^xs.length := by
  induction xs with
  | nil => simp [product]
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := hs a (by simp)
    have ht : ∀ b ∈ xs, 0 ≤ b ∧ b ≤ 1 := by
      intro b h
      exact hs b (by simp [h])
    have hR : 0 ≤ 1/(1-x) := div_nonneg (by norm_num) (by linarith)
    simp only [product,List.length_cons,norm_mul,pow_succ]
    calc
      ‖holding a u‖*‖product u xs‖ ≤ (1/(1-x))*(1/(1-x))^xs.length :=
        mul_le_mul (holding_majorant a x u ha hb hx hx1 hu) (ih ht) (norm_nonneg _) hR
      _ = _ := mul_comm _ _

/-- No spectral information is lost when passing the bound to the mixture. -/
theorem eval_majorant (ps : List Atom) (x : ℝ) (u : ℂ) (N : ℕ)
    (hs : ∀ p ∈ ps, admissible p ∧ p.scales.length ≤ N)
    (hx : 0 ≤ x) (hx1 : x < 1) (hu : u.re ≤ x) :
    ‖eval u ps‖ ≤ (ps.map Atom.weight).sum*(1/(1-x))^N := by
  have hp : 0 < 1-x := sub_pos.mpr hx1
  have hR : 1 ≤ 1/(1-x) := (le_div_iff₀ hp).2 (by linarith)
  induction ps with
  | nil => simp [eval]
  | cons p ps ih =>
    obtain ⟨⟨hw,ha⟩,hl⟩ := hs p (by simp)
    have ht : ∀ v ∈ ps, admissible v ∧ v.scales.length ≤ N := by
      intro v hv
      exact hs v (by simp [hv])
    have hprod := (product_majorant p.scales x u ha hx hx1 hu).trans
      (pow_le_pow_right₀ hR hl)
    simp only [eval,List.map_cons,List.sum_cons,add_mul]
    calc
      ‖(p.weight:ℂ)*product u p.scales + eval u ps‖ ≤
        ‖(p.weight:ℂ)*product u p.scales‖ + ‖eval u ps‖ := norm_add_le _ _
      _ = p.weight*‖product u p.scales‖ + ‖eval u ps‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hprod hw) (ih ht)

/-- Uniform growth bound for the literal registered minimum matching transform. -/
theorem registered_integral_majorant {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (x : ℝ) (u : ℂ) (hx : 0 ≤ x) (hx1 : x < 1) (hr : u.re ≤ x) (hu : ‖u‖ < 1) :
    ‖WastlundGhostPhysicalTriangle.registeredIntegralValue k m n (argument m n k u)‖
      ≤ (1/(1-x))^(2*k-1) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := lt_of_lt_of_le hk0 hm
  have hn0 : 0 < n := lt_of_lt_of_le hk0 hn
  let d : ℝ := (m:ℝ)*n/k
  have hd : 0 < d := by dsimp [d]; positivity
  have harg : argument m n k u = (d:ℂ)*u := by simp [argument,d]
  have hz : ‖argument m n k u‖ < d := by
    rw [harg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    simpa using mul_lt_mul_of_pos_left hu hd
  rw [integral_eq_products hk hm hn u hz]
  have h := eval_majorant (terminal m n k) x u (2*k-1)
    (fun p hp => terminal_control hm hn p hp) hx hx1 hr
  simpa [weights hk0 hm hn] using h

end WastlundQueueAnalyticMajorant
