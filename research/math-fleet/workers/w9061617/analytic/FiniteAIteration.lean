import AveragedCorrelation
import FiniteACorrelation

namespace Fleet687.ClassicalPairs
open Finset

/-- The shift at level j is averaged with denominator H j. The missing shift
zero is already accounted for by the diagonal term of van der Corput's inequality. -/
noncomputable def shiftBoxMean (H : ℕ → ℕ) : ℕ → (List ℕ → ℝ) → ℝ
  | 0, f => f []
  | j+1, f => shiftBoxMean H j (fun xs ↦ (∑ h ∈ Ico 1 (H j), f (h::xs)) / H j)

private theorem shiftBox_square (H : ℕ → ℕ) (hH : ∀ i, 0 < H i) (j : ℕ)
    (f g : List ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (pointwise : ∀ xs, (f xs)^2 ≤ A + B * g xs) :
    (shiftBoxMean H j f)^2 ≤ A + B * shiftBoxMean H j g := by
  induction j generalizing f g with
  | zero => exact pointwise []
  | succ j ih =>
    apply ih
    intro xs
    have pos : 0 < (H j : ℝ) := by exact_mod_cast hH j
    have count : ((Ico 1 (H j)).card : ℝ) ≤ H j := by
      exact_mod_cast (show (Ico 1 (H j)).card ≤ H j by rw [Nat.card_Ico]; omega)
    exact mean_square_step (Ico 1 (H j)) (fun h ↦ f (h::xs)) (fun h ↦ g (h::xs))
      pos count hA (fun h _ ↦ pointwise (h::xs))

def naturalDiff : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], f, n => f n
  | h::hs, f, n => naturalDiff hs f (n+h) - naturalDiff hs f n

noncomputable def correlationRatio (f : ℕ → ℝ) (P a b : ℕ) (hs : List ℕ) : ℝ :=
  ‖∑ n ∈ Icc a (b-hs.sum), É.æ (naturalDiff hs f n)‖ / P

private theorem correlationRatio_step (f : ℕ → ℝ) {P a b H : ℕ} (hs : List ℕ)
    (hH : 0 < H) (hHP : H ≤ P) (ha : P ≤ a) (hb : b ≤ 2*P) :
    (correlationRatio f P a b hs)^2 ≤
      4 / (H:ℝ) + 4 * ((∑ h ∈ Ico 1 H, correlationRatio f P a b (h::hs)) / H) := by
  let s := fun h : ℕ ↦ ‖∑ n ∈ Icc a ((b-hs.sum)-h),
    É.æ (naturalDiff hs f (n+h) - naturalDiff hs f n)‖
  have raw := finite_A_weighted (naturalDiff hs f) hH hHP ha ((Nat.sub_le b hs.sum).trans hb)
    s (fun _ ↦ norm_nonneg _) (fun _ _ _ ↦ le_rfl)
  have eq (h : ℕ) : correlationRatio f P a b (h::hs) = s h/P := by
    rw [correlationRatio, List.sum_cons]
    simp only [s, naturalDiff, Nat.sub_sub, Nat.add_comm h]
  simp_rw [eq]
  rw [← Finset.sum_div, correlationRatio, div_pow]
  have pp : 0 < (P:ℝ) := by exact_mod_cast hH.trans_le hHP
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  apply (div_le_iff₀ (sq_pos_of_pos pp)).2
  calc
    _ ≤ _ := raw
    _ = _ := by field_simp [pp.ne', hh.ne']; ring

/-- After arbitrary adjustable A-steps, a bound for the terminal averaged
correlation implies a bound for the original exponential sum. -/
theorem iterate_finite_A (f : ℕ → ℝ) {P a b r : ℕ} (H : ℕ → ℕ)
    (ha : P ≤ a) (hb : b ≤ 2*P) (hH : ∀ i, 0 < H i) (hHP : ∀ i, i < r → H i ≤ P)
    {W B : ℝ} (hW : 0 ≤ W)
    (diagonal : ∀ j, j < r → 1/(H j : ℝ) ≤ W^(2^(j+1)))
    (terminal : shiftBoxMean H r (correlationRatio f P a b) ≤ B*W^(2^r)) :
    ‖∑ n ∈ Icc a b, É.æ (f n)‖ / P ≤ max 1 (max 8 B) * W := by
  let t := fun j ↦ shiftBoxMean H j (correlationRatio f P a b)
  have step (j : ℕ) (hj : j < r) : t j ^ 2 ≤ 4*(W^(2^(j+1))+t (j+1)) := by
    have sq := shiftBox_square H hH j (correlationRatio f P a b)
      (fun xs ↦ (∑ h ∈ Ico 1 (H j), correlationRatio f P a b (h::xs)) / H j)
      (by positivity : 0 ≤ 4 / (H j : ℝ))
      (fun xs ↦ correlationRatio_step f xs (hH j) (hHP j hj) ha hb)
    change t j ^ 2 ≤ 4 / (H j:ℝ) + 4*t (j+1) at sq
    linarith [diagonal j hj]
  have main := iterate_correlation_means r t (show (0:ℝ) ≤ 4 by norm_num) hW step terminal
  simpa [t, shiftBoxMean, correlationRatio, naturalDiff] using main

#print axioms iterate_finite_A
end Fleet687.ClassicalPairs
