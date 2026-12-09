import QueueCenteredPivot

noncomputable section
namespace WastlundQueueStageGeometry
open WastlundQueueCenteredPivot

def fraction (J d : ℕ) : ℝ := (d:ℝ)/J
def keep (J : ℕ) : ℂ := 1-1/(J:ℂ)
def gain (J : ℕ) (t : ℝ) (x : ℂ) (d : ℕ) := T t (fraction J d) x
def carry (J : ℕ) (t : ℝ) (x : ℂ) (d : ℕ) := A t (fraction J d) x
def previousFraction (J d : ℕ) : ℂ := (fraction J (d-1):ℂ)

theorem frac_bounds {J d : ℕ} (hj : 0 < J) (hd : d ≤ J) :
    0 ≤ fraction J d ∧ fraction J d ≤ 1 := by
  have hp : (0:ℝ) < J := by exact_mod_cast hj
  exact ⟨by unfold fraction; positivity, (div_le_one hp).mpr (by exact_mod_cast hd)⟩

theorem keep_bound {J : ℕ} (hj : 0 < J) : ‖keep J‖ ≤ 1 := by
  have h1 : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hpos : (0:ℝ) < J := by exact_mod_cast hj
  have hlo : 0 ≤ 1-1/(J:ℝ) := by linarith only [(div_le_one hpos).mpr h1]
  have eq : keep J=Complex.ofReal (1-1/(J:ℝ)) := by unfold keep; push_cast; rfl
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlo]
  linarith only [one_div_nonneg.mpr hpos.le]

theorem coeff {J : ℕ} (hj : 0 < J) (t : ℝ) (x : ℂ) (l : ℕ) :
    carry J t x (l+2)-gain J t x (l+2)*keep J = -gain J t x (l+2)*previousFraction J (l+2) := by
  simp only [carry,gain,keep,previousFraction,A,Complex.ofReal_sub,Complex.ofReal_one]
  unfold fraction
  simp only [show l+2-1=l+1 by omega,Complex.ofReal_div,Complex.ofReal_natCast,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  push_cast
  ring

theorem all_bounds {J : ℕ} (hj : 0 < J) (t : ℝ) (x : ℂ) (ht : t ≤ 1/30)
    (hx : 0 < x.re) (hi : 1/2 ≤ (x⁻¹).re) :
    (∀ l, l+1 ≤ J → ‖carry J t x (l+1)‖ ≤ 1) ∧
    (∀ l, l+1 ≤ J → ‖gain J t x (l+1)‖ ≤ 3) ∧
    (∀ l, l+2 ≤ J → ‖previousFraction J (l+2)‖ ≤ 3*(1-‖carry J t x (l+2)‖)) ∧
    (∀ l, l+2 ≤ J → 2*‖1-carry J t x (l+1)‖ ≤ (17/6)*Real.sqrt (1-‖carry J t x (l+2)‖)) := by
  have hraw (d : ℕ) (hd : d ≤ J) := bounds ht (frac_bounds hj hd).1 (frac_bounds hj hd).2 hx hi
  have hJ : 0 ≤ (J:ℝ) := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro l hl
    have h := (hraw _ hl).2
    have h0 := (frac_bounds hj hl).1
    unfold carry
    linarith
  · intro l hl
    exact (hraw _ hl).1
  · intro l hl
    unfold previousFraction
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (frac_bounds hj (by omega : l+2-1 ≤ J)).1]
    apply le_trans _ (hraw _ hl).2
    apply div_le_div_of_nonneg_right _ hJ
    exact_mod_cast (show l+2-1 ≤ l+2 by omega)
  · intro l hl
    have hle : fraction J (l+1) ≤ fraction J (l+2) := by
      apply div_le_div_of_nonneg_right _ hJ
      exact_mod_cast (show l+1 ≤ l+2 by omega)
    have hlt : t < 1 := by linarith
    have hmono := complement_mono hlt (frac_bounds hj (by omega : l+1 ≤ J)).1 hle (frac_bounds hj hl).2 hx
    apply (mul_le_mul_of_nonneg_left hmono (by norm_num : (0:ℝ) ≤ 2)).trans
    exact complement_sqrt hlt (frac_bounds hj hl).1 (frac_bounds hj hl).2 hx

end WastlundQueueStageGeometry
