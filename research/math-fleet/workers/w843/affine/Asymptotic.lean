import Budget

/-! Every center with a fixed number of exceptions has a survivor within
x^(1+ε). The threshold separating small and large exceptions is logarithmic. -/

namespace Fleet687.AffineAsymptotic

open Nat Finset Filter Real Fleet687.AffineCenter Fleet687.AffineBudget

/-- The lower Chebyshev estimate used by the canonical R3.H2.R2 proof. -/
theorem pi_log_lower {n : ℕ} (hn : 64≤n) : (n:ℝ)≤4*(n.primeCounting:ℝ)*Real.log n := by
  have h64 : 64≤(n:ℝ) := by exact_mod_cast hn
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by linarith)
  have id : Real.log ((n:ℝ)+1)=Real.log (((n:ℝ)+1)/8)+Real.log 8 := by rw [Real.log_div (by positivity) (by norm_num)]; ring
  have le : Real.log ((n:ℝ)+1)≤(n:ℝ)/4 := by
    rw [id]; linarith [Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/8 by positivity),
      Real.log_le_sub_one_of_pos (by norm_num : 0<(8:ℝ))]
  have h := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge n)
  have l2 : (1:ℝ)/2≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg n)]

theorem threshold_budget {k x T : ℕ} (x64 : 64 ≤ x) (hT : 0 < T)
    (many : 2*k ≤ x.primeCounting) (cover : 8*(k:ℝ)*Real.log x ≤ T) :
    k*(x/T+1) ≤ x.primeCounting := by
  have raw : (2:ℝ)*k*x ≤ (T:ℝ)*x.primeCounting := calc
    _ ≤ (2:ℝ)*k*(4*(x.primeCounting:ℝ)*Real.log x) :=
         mul_le_mul_of_nonneg_left (pi_log_lower x64) (by positivity)
    _ = (8*(k:ℝ)*Real.log x)*x.primeCounting := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cover (by positivity)
  have step : 2*k*x ≤ T*x.primeCounting := by exact_mod_cast raw
  have mul : T*(2*(k*(x/T))) ≤ T*x.primeCounting := calc
    _ = 2*k*(T*(x/T)) := by ring
    _ ≤ 2*k*x := Nat.mul_le_mul_left _ (Nat.mul_div_le x T)
    _ ≤ _ := step
  have half := Nat.le_of_mul_le_mul_left mul hT
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Uniformity over all centers with at most k exceptional small primes;
M, k and the positive real exponent are fixed before x varies. -/
theorem near_linear_bounded_exceptions (M k : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s : ℕ, (exceptions M x s).card ≤ k →
      ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ (x:ℝ)^(1+ε) ∧ (s+n).Coprime (primorial x) := by
  obtain ⟨W, hW, near⟩ := bounded_exception_window M k hM
  let C : ℝ := 8*(k:ℝ)+W+2
  have cpos : 0 < C := by dsimp [C]; positivity
  have Kpos : 0 < (W:ℝ)*C^k := mul_pos (by exact_mod_cast hW) (pow_pos cpos k)
  have small := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).bound (one_div_pos.mpr Kpos)
  have cofinal : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max 64 (M*W)),
    Nat.tendsto_primeCounting.eventually_ge_atTop (2*k),
    (Real.tendsto_log_atTop.comp cofinal).eventually_ge_atTop 1,
    cofinal.eventually small] with x hx many hlog gain
  have x64 : 64 ≤ x := (le_max_left ..).trans hx
  have mx : M*W ≤ x := (le_max_right ..).trans hx
  have xpos : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  change 1 ≤ Real.log (x:ℝ) at hlog
  have log0 : 0 ≤ log (x:ℝ) := by linarith
  change ‖log (x:ℝ) ^ (k:ℝ)‖ ≤ 1/((W:ℝ)*C^k)*‖(x:ℝ)^ε‖ at gain
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg log0 k),
    Real.norm_of_nonneg (Real.rpow_nonneg xpos.le ε)] at gain
  have absorb : (W:ℝ)*C^k*(log (x:ℝ))^k ≤ (x:ℝ)^ε := by
    have p : (log (x:ℝ))^k ≤ (x:ℝ)^ε / ((W:ℝ)*C^k) := calc
      _ ≤ 1/((W:ℝ)*C^k)*(x:ℝ)^ε := gain
      _ = _ := by ring
    simpa only [mul_comm] using (le_div_iff₀ Kpos).mp p
  let T := ⌈8*(k:ℝ)*log (x:ℝ)⌉₊ + W + 1
  have WT : W ≤ T := by dsimp [T]; omega
  have hT : 0 < T := hW.trans_le WT
  have cover : 8*(k:ℝ)*Real.log x ≤ (T:ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈8*(k:ℝ)*log (x:ℝ)⌉₊ ≤ T by dsimp [T]; omega)
  have Tbound : (T:ℝ) ≤ C*log (x:ℝ) := by
    have round := Nat.ceil_lt_add_one (show 0 ≤ 8*(k:ℝ)*log (x:ℝ) by positivity)
    have scale := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (W:ℝ)+2 by positivity)
    dsimp [T, C]
    push_cast
    nlinarith only [round, scale]
  intro s count
  obtain ⟨n, hn, bound, safe⟩ := near x T x64 mx WT (threshold_budget x64 hT many cover) s count
  refine ⟨n, hn, ?_, safe⟩
  calc
    (n:ℝ) ≤ ((T^k*(W*x):ℕ):ℝ) := by exact_mod_cast bound
    _ = (W:ℝ)*(T:ℝ)^k*(x:ℝ) := by push_cast; ring
    _ ≤ (W:ℝ)*(C*log (x:ℝ))^k*(x:ℝ) := by gcongr
    _ = ((W:ℝ)*C^k*(log (x:ℝ))^k)*(x:ℝ) := by rw [mul_pow]; ring
    _ ≤ (x:ℝ)^ε*(x:ℝ) := mul_le_mul_of_nonneg_right absorb xpos.le
    _ = (x:ℝ)^(1+ε) := by rw [Real.rpow_add xpos, Real.rpow_one]; ring

/-- A long covered interval forces arbitrarily many exceptional small primes
at every center with enough room to its right. -/
theorem exceptional_count_of_gap (M k : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ b L c : ℕ, c+⌈(x:ℝ)^(1+ε)⌉₊ ≤ L →
      (∀ n ∈ Icc 1 L, ¬(b+n).Coprime (primorial x)) →
      k < (exceptions M x (b+c)).card := by
  filter_upwards [near_linear_bounded_exceptions M k hM ε hε] with x near
  intro b L c room covered
  by_contra! few
  obtain ⟨n, positive, bound, safe⟩ := near (b+c) few
  have cap : n ≤ ⌈(x:ℝ)^(1+ε)⌉₊ := by exact_mod_cast bound.trans (Nat.le_ceil _)
  apply covered (c+n) (mem_Icc.mpr ⟨by omega, (Nat.add_le_add_left cap c).trans room⟩)
  simpa only [Nat.add_assoc] using safe

/-- A fixed M and any prescribed fixed count k suffice in the equivalent
residual. The surviving-interval conclusion and its canonical size
hypotheses are kept exactly as in R3.H2. -/
def ManyExceptionsResidual (M k : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x:ℝ)^(1+ε)⌉₊
    ∀ b : ℕ, L^3 < b^2 → 2*b+L < primorial x →
      (∀ c : ℕ, c+⌈(x:ℝ)^(1+ε/2)⌉₊ ≤ L → k < (exceptions M x (b+c)).card) →
      ∃ n ∈ Icc 1 L, (b+n).Coprime (primorial x)

theorem canonical_residual_iff_many (M k : ℕ) (hM : 1 ≤ M) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3.H2 ↔ ManyExceptionsResidual M k := by
  constructor
  · intro original ε hε
    filter_upwards [original ε hε] with x hx
    intro _length b hb hprim _
    exact hx b hb hprim
  · intro restricted ε hε
    filter_upwards [restricted ε hε, exceptional_count_of_gap M k hM (ε/2) (half_pos hε)]
      with x hx many
    intro b hb hprim
    by_contra gap
    apply gap
    apply hx b hb hprim
    intro c room
    apply many b _ c room
    exact fun n hn good => gap ⟨n, hn, good⟩

#print axioms canonical_residual_iff_many
#print axioms near_linear_bounded_exceptions
#print axioms exceptional_count_of_gap

end Fleet687.AffineAsymptotic
