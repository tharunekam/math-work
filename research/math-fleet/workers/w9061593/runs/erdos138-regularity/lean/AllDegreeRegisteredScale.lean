import RegisteredLargeIntervalInverse

namespace E138Regularity
open OMA.E138Regularity

private theorem registered_base_le {k d : ℕ} :
    intervalTolerance k/(8*((d+2:ℕ):ℝ))≤tolerance k/4 ∧ tolerance k≤1 := by
  have half : intervalTolerance k=tolerance k/2 := by
    unfold intervalTolerance tolerance
    field_simp <;> ring
  have pos : 0<tolerance k := by unfold tolerance; positivity
  have dd : (2:ℝ)≤((d+2:ℕ):ℝ) := by exact_mod_cast (show 2≤d+2 by omega)
  constructor
  · rw [half]
    calc
      _ ≤ (tolerance k/2)/2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  · unfold tolerance
    apply (div_le_one (by positivity)).mpr
    have c : (1:ℝ) ≤ ((k+1:ℕ):ℝ)^3 :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have p : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have product := one_le_mul_of_one_le_of_one_le c p
    nlinarith

/-- The Chapman gain always fits the empirical singleton deficit coming
from the original signed (d+1)-cube. -/
theorem registered_gain_fits_cube_deficit (k d : ℕ) :
    2*(4:ℝ)^(d+1)*chapmanGain k d≤tolerance k^(2^(d+1)) := by
  let b := intervalTolerance k/(8*((d+2:ℕ):ℝ))
  let a := 2^(d+1)
  let E := 2^(d+1+2^(d+10))
  have bin : b≤tolerance k/4 := (registered_base_le (k:=k) (d:=d)).1
  have tu := (registered_base_le (k:=k) (d:=d)).2
  have bp : 0≤b := by dsimp [b,intervalTolerance];positivity
  have bu : b≤1 := by linarith
  have tp : 0≤tolerance k := by unfold tolerance; positivity
  have aE : a≤E := Nat.pow_le_pow_right (by decide) (by omega)
  have bdec : b^E≤b^a := by
    calc
      b^E = b^a*b^(E-a) := by rw [←pow_add]; congr 1;omega
      _ ≤ b^a*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ bp bu) (pow_nonneg bp _)
      _ = _ := mul_one _
  have small : b^E≤(tolerance k/4)^a := bdec.trans (pow_le_pow_left₀ bp bin a)
  have four : (4:ℝ)^(d+1)≤4^a :=
    (pow_le_pow_right₀ (by norm_num) (show d+1≤2^(d+1) from Nat.lt_two_pow_self.le))
  have scaled : (4:ℝ)^(d+1)*(tolerance k/4)^a≤tolerance k^a := by
    calc
      _ ≤ (4:ℝ)^a*(tolerance k/4)^a :=
        mul_le_mul_of_nonneg_right four (by positivity)
      _ = _ := by rw [←mul_pow]; congr 1;ring
  change 2*(4:ℝ)^(d+1)*((1/4)*b^E)≤tolerance k^a
  have c := mul_le_mul_of_nonneg_left small (by positivity : 0≤(4:ℝ)^(d+1))
  have right : 0≤(4:ℝ)^(d+1)*b^E := by positivity
  linarith only [c,scaled,right]

/-- Every short original host is discharged for every k and every degree.
Each remaining counterexample would already lie in the large-host regime. -/
theorem interval_inverse_of_large_all_degrees (k d : ℕ)
    (large : LargeIntervalInverseAt k d) : IntervalInverseAt k d := by
  intro M hm χ energy
  by_cases big : 1<chapmanGain k d*(M:ℝ)^chapmanGain k d
  · exact large M hm big χ energy
  · have pos : 0<tolerance k^(2^(d+1)) := by unfold tolerance; positivity
    exact red_singleton_of_short_length (s:=d+1) χ hm pos
      (registered_gain_fits_cube_deficit k d) (le_of_not_gt big) energy

/-- Explicit natural double-logarithmic size available on every remaining
host, without parity or lower-bound assumptions on the original colour length. -/
theorem registered_large_host_loglog {k d M : ℕ} (hm : 0<M)
    (large : 1<chapmanGain k d*(M:ℝ)^chapmanGain k d) :
    (2:ℝ)^(d+2^(d+10)) < Real.log (Real.log (M:ℝ)) := by
  let g := chapmanGain k d
  let E : ℕ := 2^(d+1+2^(d+10))
  let b := intervalTolerance k/(8*((d+2:ℕ):ℝ))
  have shape : g=(1/4)*b^E := rfl
  have bp : 0<b := by dsimp [b,intervalTolerance]; positivity
  have h := registered_base_le (k:=k) (d:=d)
  have halfB : b≤(2:ℝ)⁻¹ := by
    change b≤tolerance k/4 ∧ tolerance k≤1 at h
    rcases h with ⟨h1,h2⟩
    have one : (2:ℝ)⁻¹=1/2 := by norm_num
    rw [one]
    linarith
  have gp : 0<g := by rw [shape]; positivity
  have gr : g≤((2:ℝ)^E)⁻¹ := by
    have p := pow_le_pow_left₀ bp.le halfB E
    rw [inv_pow] at p
    calc
      g = (1/4)*b^E := shape
      _ ≤ 1*b^E := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg bp.le E)
      _ ≤ _ := by rwa [one_mul]
  have hi := Real.log_le_log gp gr
  rw [Real.log_inv,Real.log_pow] at hi
  have half : (1/2:ℝ)≤Real.log 2 := by
    have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at z
    norm_num at z ⊢
    linarith
  have eq : (E:ℝ)=2*(2:ℝ)^(d+2^(d+10)) := by
    dsimp [E]
    push_cast
    rw [show d+1+2^(d+10)=(d+2^(d+10))+1 by omega,pow_succ]
    ring
  have full : (2:ℝ)^(d+2^(d+10))≤ -Real.log g := by
    have t := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg E)
    rw [eq] at t hi
    linarith only [t,hi]
  have needed : 1≤ -Real.log g := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans full
  have mr : 0<(M:ℝ) := by exact_mod_cast hm
  change 1<g*(M:ℝ)^g at large
  have growth := Real.log_pos large
  rw [Real.log_mul gp.ne' (Real.rpow_pos_of_pos mr g).ne',Real.log_rpow mr g] at growth
  have above : g⁻¹ < Real.log (M:ℝ) := by
    rw [←one_div]
    apply (div_lt_iff₀ gp).mpr
    nlinarith only [growth,needed]
  have last := Real.log_lt_log (inv_pos.mpr gp) above
  rw [Real.log_inv] at last
  exact full.trans_lt last

end E138Regularity
