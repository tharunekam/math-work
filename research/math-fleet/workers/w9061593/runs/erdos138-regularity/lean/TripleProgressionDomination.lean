import ProgressionDifferenceDomination

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

private theorem progression_nonnegative {p : ℕ} [NeZero p] (b q : ZMod p) (L : ℕ)
    (F : ZMod p → ℝ) (pos : ∀ x,0≤F x) : 0≤progressionMean b q L F :=
  div_nonneg (sum_nonneg fun j _ => pos _) (Nat.cast_nonneg _)

private theorem endpoint_nonnegative {p : ℕ} [NeZero p] (b q : ZMod p) (L : ℕ)
    (F : ZMod p → ℝ) (pos : ∀ x,0≤F x) : 0≤progressionEndpointMean b q L F :=
  div_nonneg (sum_nonneg fun a _ => sum_nonneg fun d _ => pos _) (sq_nonneg _)

private theorem endpoint_mono {p : ℕ} [NeZero p] (b q : ZMod p) (L : ℕ)
    {F H : ZMod p → ℝ} (le : ∀ x,F x≤H x) :
    progressionEndpointMean b q L F≤progressionEndpointMean b q L H :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => sum_le_sum (fun d _ => le _))) (sq_nonneg _)

private theorem endpoint_scale {p : ℕ} [NeZero p] (b q : ZMod p) (L : ℕ)
    (s : ℝ) (F : ZMod p → ℝ) :
    progressionEndpointMean b q L (fun u => s*F u)=s*progressionEndpointMean b q L F := by
  unfold progressionEndpointMean
  simp_rw [← Finset.mul_sum]
  ring

/-- All three frequency shifts share the same window size and step.
Replacing each interval by differences of its two endpoints loses
a factor of at most 64 for any nonnegative real energy. -/
theorem triple_progression_domination {p : ℕ} [NeZero p] (b₁ b₂ b₃ q : ZMod p)
    (L : ℕ) (hL : 0<L) (F : ZMod p → ZMod p → ZMod p → ℝ) (pos : ∀ u v w,0≤F u v w) :
    progressionMean b₁ q L (fun u => progressionMean b₂ q L (fun v => progressionMean b₃ q L (F u v))) ≤
      64*progressionEndpointMean b₁ q L
        (fun u => progressionEndpointMean b₂ q L (fun v => progressionEndpointMean b₃ q L (F u v))) := by
  let W (u v : ZMod p) := progressionEndpointMean b₃ q L (F u v)
  let V (u : ZMod p) := progressionEndpointMean b₂ q L (W u)
  have last (u v : ZMod p) : progressionMean b₃ q L (F u v)≤4*W u v :=
    normalized_progression_domination b₃ q L hL _ (pos u v)
  have middle (u : ZMod p) :
      progressionMean b₂ q L (fun v => progressionMean b₃ q L (F u v))≤16*V u := by
    have h := normalized_progression_domination b₂ q L hL _
      (fun v => progression_nonnegative b₃ q L _ (pos u v))
    have push := endpoint_mono b₂ q L (last u)
    rw [endpoint_scale] at push
    change _≤4*V u at push
    linarith only [h,push]
  have first := normalized_progression_domination b₁ q L hL _
    (fun u => progression_nonnegative b₂ q L _ (fun v => progression_nonnegative b₃ q L _ (pos u v)))
  have upper := endpoint_mono b₁ q L middle
  rw [endpoint_scale] at upper
  change _≤64*progressionEndpointMean b₁ q L V
  linarith only [first,upper]

end E138Regularity.Higher
