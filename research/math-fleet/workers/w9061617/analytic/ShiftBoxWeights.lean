import FiniteAIteration
import ShiftPowerAverage

namespace Fleet687.ClassicalPairs
open Finset

def validShifts (H : ℕ → ℕ) : ℕ → List ℕ → Prop
  | 0, xs => xs = []
  | _+1, [] => False
  | j+1, h::xs => h ∈ Ico 1 (H j) ∧ validShifts H j xs

theorem shiftBoxMean_mono (H : ℕ → ℕ) (j : ℕ) (f g : List ℕ → ℝ)
    (bound : ∀ xs, validShifts H j xs → f xs ≤ g xs) :
    shiftBoxMean H j f ≤ shiftBoxMean H j g := by
  induction j generalizing f g with
  | zero => exact bound [] rfl
  | succ j ih =>
    apply ih
    intro xs valid
    exact div_le_div_of_nonneg_right
      (sum_le_sum (fun h hh ↦ bound (h::xs) ⟨hh,valid⟩)) (Nat.cast_nonneg _)

theorem shiftBoxMean_linear (H : ℕ → ℕ) (j : ℕ) (f g : List ℕ → ℝ) (a b : ℝ) :
    shiftBoxMean H j (fun xs ↦ a*f xs+b*g xs) =
      a*shiftBoxMean H j f+b*shiftBoxMean H j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    simp only [shiftBoxMean, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
    apply ih

theorem shiftBoxMean_product (H : ℕ → ℕ) (j : ℕ) (w : ℕ → ℝ) :
    shiftBoxMean H j (fun xs ↦ (xs.map w).prod) =
      ∏ i ∈ range j, (∑ h ∈ Ico 1 (H i), w h) / H i := by
  induction j with
  | zero => simp [shiftBoxMean]
  | succ j ih =>
    let k := (∑ h ∈ Ico 1 (H j), w h) / H j
    have eq (xs : List ℕ) : (∑ h ∈ Ico 1 (H j), ((h::xs).map w).prod) / H j =
        k*(xs.map w).prod + 0*(xs.map w).prod := by
      simp only [k,List.map_cons,List.prod_cons,← sum_mul]
      ring
    rw [shiftBoxMean, prod_range_succ]
    simp_rw [eq]
    rw [shiftBoxMean_linear, ih]
    simp [k, mul_comm]

/-- The averaged square-root loss and inverse square-root gain for each positive
A-shift. The latter follows from the integral bound for a decreasing power. -/
theorem shift_half_means {H : ℕ} (hH : 0 < H) :
    (∑ h ∈ Ico 1 H, Real.sqrt h) / H ≤ Real.sqrt H ∧
    (∑ h ∈ Ico 1 H, (h:ℝ)^(-(1:ℝ)/2)) / H ≤ 2/Real.sqrt H := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  have sp := Real.sqrt_pos.2 hp
  have count : ((Ico 1 H).card : ℝ) ≤ H := by
    exact_mod_cast (show (Ico 1 H).card ≤ H by rw [Nat.card_Ico]; omega)
  constructor
  · apply (div_le_iff₀ hp).2
    calc
      _ ≤ ∑ _h ∈ Ico 1 H, Real.sqrt H := sum_le_sum fun h hh ↦
        Real.sqrt_le_sqrt (by exact_mod_cast (mem_Ico.mp hh).2.le)
      _ = ((Ico 1 H).card : ℝ) * Real.sqrt H := by simp [nsmul_eq_mul]
      _ ≤ Real.sqrt H * H := by
        rw [mul_comm (Real.sqrt (H:ℝ))]
        exact mul_le_mul_of_nonneg_right count sp.le
  · calc
      _ ≤ (2*Real.sqrt H)/H := div_le_div_of_nonneg_right (sum_inverse_sqrt H) hp.le
      _ = 2/Real.sqrt H := (div_eq_div_iff hp.ne' sp.ne').2 (by nlinarith [Real.sq_sqrt hp.le])

private theorem shiftBoxMean_one_le (H : ℕ → ℕ) (hH : ∀ j, 0 < H j) (j : ℕ) :
    shiftBoxMean H j (fun _ ↦ 1) ≤ 1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine (shiftBoxMean_mono H j _ (fun _ ↦ 1) (fun _ _ ↦ ?_)).trans ih
    apply (div_le_iff₀ (show 0 < (H j : ℝ) by exact_mod_cast hH j)).2
    simp only [sum_const, nsmul_eq_mul, mul_one, one_mul]
    exact_mod_cast (show (Ico 1 (H j)).card ≤ H j by rw [Nat.card_Ico]; omega)

private theorem shiftBoxMean_plus_const (H : ℕ → ℕ) (j : ℕ) (f : List ℕ → ℝ) (c : ℝ) :
    shiftBoxMean H j (fun hs ↦ c + f hs) =
      c*shiftBoxMean H j (fun _ ↦ 1) + shiftBoxMean H j f := by
  simpa only [mul_one, one_mul] using shiftBoxMean_linear H j (fun _ ↦ 1) f c 1

/-- All factors from the last differencing step can be averaged independently. -/
theorem average_terminal_halves (H : ℕ → ℕ) (j : ℕ) (f : List ℕ → ℝ) {c a b : ℝ}
    (hH : ∀ i, 0 < H i) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pointwise : ∀ xs, validShifts H j xs →
      f xs ≤ c + (a*(xs.map (fun h ↦ Real.sqrt h)).prod +
        b*(xs.map (fun h ↦ (h:ℝ)^(-(1:ℝ)/2))).prod)) :
    shiftBoxMean H j f ≤ c + (a*(∏ i ∈ range j, Real.sqrt (H i)) +
      b*(∏ i ∈ range j, 2/Real.sqrt (H i))) := by
  refine (shiftBoxMean_mono H j f _ pointwise).trans ?_
  rw [shiftBoxMean_plus_const, shiftBoxMean_linear, shiftBoxMean_product, shiftBoxMean_product]
  apply add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (shiftBoxMean_one_le H hH j) hc)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ ha
    exact Finset.prod_le_prod (fun i _ ↦ div_nonneg
      (sum_nonneg fun h _ ↦ Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      (fun i _ ↦ (shift_half_means (hH i)).1)
  · apply mul_le_mul_of_nonneg_left _ hb
    exact Finset.prod_le_prod (fun i _ ↦ div_nonneg
      (sum_nonneg fun h _ ↦ Real.rpow_nonneg (Nat.cast_nonneg h) _) (Nat.cast_nonneg _))
      (fun i _ ↦ (shift_half_means (hH i)).2)

#print axioms average_terminal_halves
#print axioms shiftBoxMean_product
#print axioms shift_half_means
end Fleet687.ClassicalPairs
