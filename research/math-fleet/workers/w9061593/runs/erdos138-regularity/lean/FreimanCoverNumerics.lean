import Mathlib

namespace E138Regularity.Higher

noncomputable def uniformFreimanRank (η : ℝ) (r : ℕ) : ℕ :=
  ⌈128*(Real.log 2+((4096*r^2*(r+2)^2 : ℕ) : ℝ)*Real.log (1/η))⌉₊

private theorem linear_le_dyadic (t : ℕ) : t ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    have positive : 0 < 2^t := by positivity
    omega

private theorem integer_rank_budget (t : ℕ) :
    128*(1+4096*t^2*(t+2)^2*t) ≤ 2^(24+5*t) := by
  let B := 2^t
  have tb : t ≤ B := linear_le_dyadic t
  have bp : 0 < B := by dsimp only [B]; positivity
  have shifted : t+2 ≤ 3*B := by omega
  calc
    _ ≤ 128*(1+4096*B^2*(3*B)^2*B) := by gcongr
    _ = 128+4718592*B^5 := by ring
    _ ≤ 16777216*B^5 := by
      have positive : 0 < B^5 := by positivity
      omega
    _ = _ := by
      rw [show 5*t=t*5 by omega, pow_add, pow_mul]
      norm_num [B]

/-- Explicit dependence on one binary log-density variable: the
one-dimensional total rank has linear binary logarithm in t, including
the logarithmic radius factor from the genuine dense Bohr theorem. -/
theorem dyadic_original_freiman_rank {η : ℝ} (t : ℕ)
    (floor : 1/(2:ℝ)^t ≤ η) : uniformFreimanRank η t ≤ 2^(24+5*t) := by
  have two : 0 < (2:ℝ)^t := by positivity
  have positive : 0 < η := (div_pos zero_lt_one two).trans_le floor
  have inverse : 1/η ≤ (2:ℝ)^t := (div_le_iff₀ positive).mpr
    (by simpa only [mul_comm η] using (div_le_iff₀ two).mp floor)
  have logTwo : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have logBound : Real.log (1/η) ≤ (t:ℝ) := by
    calc
      _ ≤ Real.log ((2:ℝ)^t) := Real.log_le_log (by positivity) inverse
      _ = (t:ℝ)*Real.log 2 := Real.log_pow _ _
      _ ≤ (t:ℝ)*1 := mul_le_mul_of_nonneg_left logTwo (by positivity)
      _ = _ := mul_one _
  let U := 4096*t^2*(t+2)^2
  have bound : 128*(Real.log 2+(U:ℝ)*Real.log (1/η)) ≤
      ((2^(24+5*t) : ℕ) : ℝ) := by
    calc
      _ ≤ 128*(1+(U:ℝ)*(t:ℝ)) := by gcongr
      _ ≤ _ := by exact_mod_cast integer_rank_budget t
  simpa only [uniformFreimanRank, U, Nat.ceil_natCast] using Nat.ceil_le_ceil bound

/-- At most 2^t input maps at density at least 2^(-t) share total rank
at most 2^(24+6t), independently of all supports. -/
theorem dyadic_total_original_rank {η : ℝ} {u t : ℕ}
    (floor : 1/(2:ℝ)^t ≤ η) (count : u ≤ 2^t) :
    max 1 ((u:ℝ)*(uniformFreimanRank η t : ℝ)) ≤ (2:ℝ)^(24+6*t) := by
  have raw : u*uniformFreimanRank η t ≤ 2^(24+6*t) := by
    calc
      _ ≤ 2^t*2^(24+5*t) := Nat.mul_le_mul count (dyadic_original_freiman_rank t floor)
      _ = _ := by rw [← pow_add, show t+(24+5*t)=24+6*t by omega]
  apply max_le
  · have pos : 1 ≤ (2:ℕ)^(24+6*t) := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast pos
  · exact_mod_cast raw


/-- The same dyadic density range gives a usable uniform original chord
radius of at least 2^(-(27+6t)). -/
theorem dyadic_original_chord_radius {η : ℝ} {t : ℕ} (floor : 1/(2:ℝ)^t ≤ η) :
    1/(2:ℝ)^(27+6*t) ≤ min 1 (η/(8*max 1 (uniformFreimanRank η t : ℝ))) := by
  let T := uniformFreimanRank η t
  have rp : (T:ℝ) ≤ (2:ℝ)^(24+5*t) := by exact_mod_cast dyadic_original_freiman_rank t floor
  have one : (1:ℝ) ≤ (2:ℝ)^(24+5*t) := one_le_pow₀ (by norm_num)
  have size : max 1 (T:ℝ) ≤ (2:ℝ)^(24+5*t) := max_le one rp
  have factor : (2:ℝ)^(27+6*t)=(2:ℝ)^t*(8*(2:ℝ)^(24+5*t)) := by
    rw [show 27+6*t=t+(3+(24+5*t)) by omega,pow_add,pow_add]
    norm_num
  apply le_min
  · exact (div_le_iff₀ (by positivity)).mpr (by simpa using
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ 2^(27+6*t)))
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul, factor]
    calc
      8*max 1 (T:ℝ) ≤ 8*(2:ℝ)^(24+5*t) := mul_le_mul_of_nonneg_left size (by positivity)
      _ = (1/(2:ℝ)^t)*((2:ℝ)^t*(8*(2:ℝ)^(24+5*t))) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right floor (by positivity)

/-- An explicit sufficient binary host threshold for the prime-cover
base. Both the logarithmic host threshold and reciprocal power
denominator have logarithms that are affine in the input log-density. -/
theorem dyadic_original_prime_threshold {η : ℝ} {u t : ℕ}
    (floor : 1/(2:ℝ)^t ≤ η) (count : u ≤ 2^t) :
    let T := uniformFreimanRank η t
    let R := max 1 ((u:ℝ)*(T:ℝ))
    let ρ := min 1 (η/(8*max 1 (T:ℝ)))
    64*R ≤ (2:ℝ)^(30+6*t) ∧
    64*R*Real.log (64/ρ) ≤ (2:ℝ)^(36+7*t) := by
  intro T R ρ
  have rank : R ≤ (2:ℝ)^(24+6*t) := dyadic_total_original_rank floor count
  have denom : 64*R ≤ (2:ℝ)^(30+6*t) := by
    calc
      _ ≤ 64*(2:ℝ)^(24+6*t) := mul_le_mul_of_nonneg_left rank (by norm_num)
      _ = _ := by rw [show 30+6*t=6+(24+6*t) by omega,pow_add (2:ℝ) 6 (24+6*t)]; norm_num
  refine ⟨denom, ?_⟩
  have chord : 1/(2:ℝ)^(27+6*t) ≤ ρ := dyadic_original_chord_radius floor
  have pos : 0 < ρ := (by positivity : (0:ℝ) < 1/2^(27+6*t)).trans_le chord
  have prod : (1:ℝ) ≤ ρ*2^(27+6*t) := (div_le_iff₀ (by positivity)).mp chord
  have ratio : 64/ρ ≤ (2:ℝ)^(33+6*t) := by
    apply (div_le_iff₀ pos).mpr
    rw [show 33+6*t=6+(27+6*t) by omega,pow_add]
    norm_num
    linarith only [prod]
  have logTwo : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have logBound : Real.log (64/ρ) ≤ ((33+6*t : ℕ) : ℝ) := by
    calc
      _ ≤ Real.log ((2:ℝ)^(33+6*t)) := Real.log_le_log (by positivity) ratio
      _ = ((33+6*t : ℕ) : ℝ)*Real.log 2 := Real.log_pow _ _
      _ ≤ ((33+6*t : ℕ) : ℝ)*1 := mul_le_mul_of_nonneg_left logTwo (by positivity)
      _ = _ := mul_one _
  have factor : 33+6*t ≤ (2:ℕ)^(6+t) := by
    have raw := linear_le_dyadic t
    have nonempty : 0 < (2:ℕ)^t := by positivity
    rw [pow_add]
    norm_num
    omega
  have room : Real.log (64/ρ) ≤ (2:ℝ)^(6+t) := logBound.trans (by exact_mod_cast factor)
  have rpos : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  calc
    _ ≤ 64*R*(2:ℝ)^(6+t) := mul_le_mul_of_nonneg_left room (by positivity)
    _ ≤ (2:ℝ)^(30+6*t)*2^(6+t) := mul_le_mul_of_nonneg_right denom (by positivity)
    _ = _ := by rw [← pow_add,show 30+6*t+(6+t)=36+7*t by omega]

end E138Regularity.Higher
