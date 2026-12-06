import Asymptotic

/-! A growing exceptional-prime count. The wheel is fixed before the number
of exceptions is read from the center. -/

namespace Fleet687.AffineGrowing

open Nat Finset Filter Real Fleet687.AffineCenter Fleet687.AffineBudget Fleet687.AffineAsymptotic

private theorem eventual_log_square : ∀ᶠ x : ℝ in atTop, 8*(Real.log x)^2 ≤ x := by
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [small, eventually_ge_atTop (0:ℝ)] with x gain hx
  change ‖Real.log x ^ (2:ℝ)‖ ≤ (1/8:ℝ)*‖x ^ (1:ℝ)‖ at gain
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hx] at gain
  linarith

/-- At most a constant times log x / log log x exceptions are permitted.
The coefficient is explicit and the conclusion is uniform in the center. -/
theorem near_linear_sparse_exceptions (M : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s : ℕ,
      ((exceptions M x s).card:ℝ)*log (log (x:ℝ)) ≤ min 1 (ε/6)*log (x:ℝ) →
      ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ (x:ℝ)^(1+ε) ∧ (s+n).Coprime (primorial x) := by
  obtain ⟨W, hW, near⟩ := bounded_exception_window_uniform M hM
  have cofinal : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logCofinal := Real.tendsto_log_atTop.comp cofinal
  filter_upwards [eventually_ge_atTop (max 64 (M*W)), cofinal.eventually eventual_log_square,
    logCofinal.eventually_ge_atTop (max 10 ((W:ℝ)+2)),
    (Real.tendsto_log_atTop.comp logCofinal).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (half_pos hε)).comp cofinal).eventually_ge_atTop (W:ℝ)]
      with x hx logSmall logLarge loglog wheel
  let L := log (x:ℝ)
  change 8*L^2 ≤ (x:ℝ) at logSmall
  change max 10 ((W:ℝ)+2) ≤ L at logLarge
  change 1 ≤ log L at loglog
  change (W:ℝ) ≤ (x:ℝ)^(ε/2) at wheel
  have x64 : 64 ≤ x := (le_max_left ..).trans hx
  have mx : M*W ≤ x := (le_max_right ..).trans hx
  have xpos : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have ten : 10 ≤ L := (le_max_left ..).trans logLarge
  have wL : (W:ℝ)+2 ≤ L := (le_max_right ..).trans logLarge
  have lpos : 0 < L := by linarith
  have piLarge : 2*L ≤ (x.primeCounting:ℝ) := by
    have pi := pi_log_lower x64
    change (x:ℝ) ≤ 4*(x.primeCounting:ℝ)*L at pi
    by_contra! bad
    have imp := mul_lt_mul_of_pos_right bad lpos
    nlinarith only [pi, imp, logSmall]
  intro s allowance
  let k := (exceptions M x s).card
  change (k:ℝ)*log L ≤ min 1 (ε/6)*L at allowance
  have kL : (k:ℝ) ≤ L := calc
    _ ≤ (k:ℝ)*log L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left loglog (Nat.cast_nonneg k)
    _ ≤ min 1 (ε/6)*L := allowance
    _ ≤ L := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 (ε/6)) lpos.le
  have many : 2*k ≤ x.primeCounting := by
    exact_mod_cast (show (2:ℝ)*k ≤ (x.primeCounting:ℝ) by linarith)
  let T := ⌈8*(k:ℝ)*L⌉₊ + W + 1
  have WT : W ≤ T := by dsimp [T]; omega
  have hT : 0 < T := hW.trans_le WT
  have tpos : 0 < (T:ℝ) := by exact_mod_cast hT
  have below : 8*(k:ℝ)*L ≤ (T:ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈8*(k:ℝ)*L⌉₊ ≤ T by dsimp [T]; omega)
  have above : (T:ℝ) ≤ 8*(k:ℝ)*L+W+2 := by
    have rounded := Nat.ceil_lt_add_one (show 0 ≤ 8*(k:ℝ)*L by positivity)
    dsimp [T]
    push_cast
    linarith
  have cube : (T:ℝ) ≤ L^3 := by
    have one : 1*L ≤ L*L := mul_le_mul_of_nonneg_right (by linarith) lpos.le
    have two := mul_le_mul_of_nonneg_right kL lpos.le
    have three : 9*L^2 ≤ L*L^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
    nlinarith only [above, wL, one, two, three]
  have logT : log (T:ℝ) ≤ 3*log L := calc
    _ ≤ log (L^3) := Real.log_le_log tpos cube
    _ = _ := by norm_num [Real.log_pow]
  have capped := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (ε/6)) lpos.le
  have exponent : (k:ℝ)*log (T:ℝ) ≤ (ε/2)*L := by
    have a := mul_le_mul_of_nonneg_left logT (Nat.cast_nonneg k)
    nlinarith only [a, allowance, capped]
  have power : (T:ℝ)^k ≤ (x:ℝ)^(ε/2) := by
    apply (Real.log_le_log_iff (pow_pos tpos k) (Real.rpow_pos_of_pos xpos _)).mp
    rw [Real.log_pow, Real.log_rpow xpos]
    exact exponent
  obtain ⟨n, positive, bound, safe⟩ :=
    near k x T x64 mx WT (threshold_budget x64 hT many below) s le_rfl
  refine ⟨n, positive, ?_, safe⟩
  calc
    (n:ℝ) ≤ ((T^k*(W*x):ℕ):ℝ) := by exact_mod_cast bound
    _ = (T:ℝ)^k*(W:ℝ)*(x:ℝ) := by push_cast; ring
    _ ≤ (x:ℝ)^(ε/2)*(x:ℝ)^(ε/2)*(x:ℝ) := by gcongr
    _ = (x:ℝ)^(ε/2+ε/2)*(x:ℝ)^((1:ℝ)) := by rw [Real.rpow_add xpos, Real.rpow_one]
    _ = (x:ℝ)^(ε/2+ε/2+1) := (Real.rpow_add xpos _ _).symm
    _ = (x:ℝ)^(1+ε) := by rw [show ε/2+ε/2+1=1+ε by ring]

/-- Every deep center in a genuinely covered interval must exceed the
explicit logarithmic exception allowance. -/
theorem growing_count_of_gap (M : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ b L c : ℕ, c+⌈(x:ℝ)^(1+ε)⌉₊ ≤ L →
      (∀ n ∈ Icc 1 L, ¬(b+n).Coprime (primorial x)) →
      min 1 (ε/6)*log (x:ℝ) < ((exceptions M x (b+c)).card:ℝ)*log (log (x:ℝ)) := by
  filter_upwards [near_linear_sparse_exceptions M hM ε hε] with x near
  intro b L c room covered
  by_contra! few
  obtain ⟨n, positive, bound, safe⟩ := near (b+c) few
  have cap : n ≤ ⌈(x:ℝ)^(1+ε)⌉₊ := by exact_mod_cast bound.trans (Nat.le_ceil _)
  apply covered (c+n) (mem_Icc.mpr ⟨by omega, (Nat.add_le_add_left cap c).trans room⟩)
  simpa only [Nat.add_assoc] using safe

/-- The exact canonical first-half survivor follows once the remaining
intervals, whose deep centers exceed the logarithmic threshold, are handled. -/
def LogarithmicResidual (M : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x:ℝ)^(1+ε)⌉₊
    ∀ b : ℕ, L^3 < b^2 → 2*b+L < primorial x →
      (∀ c : ℕ, c+⌈(x:ℝ)^(1+ε/2)⌉₊ ≤ L →
        min 1 ((ε/2)/6)*log (x:ℝ) < ((exceptions M x (b+c)).card:ℝ)*log (log (x:ℝ))) →
      ∃ n ∈ Icc 1 L, (b+n).Coprime (primorial x)

theorem canonical_residual_iff_growing (M : ℕ) (hM : 1 ≤ M) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3.H2 ↔ LogarithmicResidual M := by
  constructor
  · intro original ε hε
    filter_upwards [original ε hε] with x hx
    intro _length b hb hprim _
    exact hx b hb hprim
  · intro restricted ε hε
    filter_upwards [restricted ε hε, growing_count_of_gap M hM (ε/2) (half_pos hε)]
      with x hx many
    intro b hb hprim
    by_contra gap
    apply gap
    apply hx b hb hprim
    intro c room
    apply many b _ c room
    exact fun n hn good => gap ⟨n, hn, good⟩

#print axioms canonical_residual_iff_growing
#print axioms near_linear_sparse_exceptions
#print axioms growing_count_of_gap

end Fleet687.AffineGrowing
