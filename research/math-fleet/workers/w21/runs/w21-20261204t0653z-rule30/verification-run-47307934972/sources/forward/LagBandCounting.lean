import Mathlib

/-!
# Simultaneous hits from bounded waiting times

Index m has a hit in every m+1 consecutive ticks. In a window of length
2H, the older indices can use the induction hypothesis on both H-tick
halves. Each of the H fresh indices from H through 2H-1 also hits once.
Summing over the indices and then over time gives the asserted bound.
-/
namespace MathFleetW21Rule30

private def bandTimeHits (hit : ℕ → ℕ → Prop) [DecidableRel hit] (A W m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range W, if hit (A+i) m then 1 else 0

private theorem bandTimeHits_add (hit : ℕ → ℕ → Prop) [DecidableRel hit]
    (A W V m : ℕ) :
    bandTimeHits hit A (W+V) m =
      bandTimeHits hit A W m + bandTimeHits hit (A+W) V m := by
  simp only [bandTimeHits, Finset.sum_range_add, Nat.add_assoc]

private theorem bandTimeHits_pos (hit : ℕ → ℕ → Prop) [DecidableRel hit]
    (freq : ∀ m : ℕ, 1 ≤ m → ∀ a : ℕ,
      ∃ t : ℕ, a ≤ t ∧ t < a+m+1 ∧ hit t m)
    {A W m : ℕ} (hm : 1 ≤ m) (hw : m < W) : 1 ≤ bandTimeHits hit A W m := by
  obtain ⟨t, hat, htm, yes⟩ := freq m hm A
  change 0 < bandTimeHits hit A W m
  simp only [bandTimeHits, Finset.sum_boole]
  apply Finset.card_pos.mpr
  refine ⟨t-A, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  rwa [show A+(t-A) = t by omega]

private theorem bandTotal_lower (hit : ℕ → ℕ → Prop) [DecidableRel hit]
    (freq : ∀ m : ℕ, 1 ≤ m → ∀ a : ℕ,
      ∃ t : ℕ, a ≤ t ∧ t < a+m+1 ∧ hit t m)
    (J A : ℕ) :
    J * 2^J ≤ 2 * ∑ m ∈ Finset.Ico 1 (2^J), bandTimeHits hit A (2^J) m := by
  induction J generalizing A with
  | zero => simp
  | succ J ih =>
    let H := 2^J
    have hH : 1 ≤ H := Nat.two_pow_pos J
    have hW : 2^(J+1) = H+H := by dsimp [H]; rw [pow_succ]; omega
    rw [hW]
    let S := ∑ m ∈ Finset.Ico 1 H, bandTimeHits hit A H m
    let T := ∑ m ∈ Finset.Ico 1 H, bandTimeHits hit (A+H) H m
    have first : J*H ≤ 2*S := ih A
    have second : J*H ≤ 2*T := ih (A+H)
    have old : (∑ m ∈ Finset.Ico 1 H, bandTimeHits hit A (H+H) m) = S+T := by
      simp only [bandTimeHits_add, Finset.sum_add_distrib, S, T]
    have fresh : H ≤ ∑ m ∈ Finset.Ico H (H+H), bandTimeHits hit A (H+H) m := by
      calc
        H = ∑ _m ∈ Finset.Ico H (H+H), (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun m hm =>
          bandTimeHits_pos hit freq (le_trans hH (Finset.mem_Ico.mp hm).1)
            (Finset.mem_Ico.mp hm).2
    have split := Finset.sum_Ico_consecutive (fun m => bandTimeHits hit A (H+H) m)
      hH (show H ≤ H+H by omega)
    rw [← split, old,
      show (J+1)*(H+H) = J*H+J*H+(H+H) by ring]
    omega

/-- Every 2^J-tick window contains a time with at least ceil(J/2)
distinct hit indices in the half-open interval from 1 to 2^J. -/
theorem lag_band_dyadic_count (hit : ℕ → ℕ → Prop) [DecidableRel hit]
    (freq : ∀ m : ℕ, 1 ≤ m → ∀ a : ℕ,
      ∃ t : ℕ, a ≤ t ∧ t < a+m+1 ∧ hit t m)
    (J A : ℕ) (hJ : 1 ≤ J) :
    ∃ t : ℕ, A ≤ t ∧ t < A+2^J ∧
      J ≤ 2 * ((Finset.Ico 1 (2^J)).filter (hit t)).card := by
  let H := 2^J
  let count (i : ℕ) := ((Finset.Ico 1 H).filter (hit (A+i))).card
  have total : J*H ≤ 2 * ∑ i ∈ Finset.range H, count i := by
    have lower := bandTotal_lower hit freq J A
    change J*H ≤ 2 * ∑ m ∈ Finset.Ico 1 H, bandTimeHits hit A H m at lower
    unfold bandTimeHits at lower
    rw [Finset.sum_comm] at lower
    have count_at (i : ℕ) :
        (∑ m ∈ Finset.Ico 1 H, if hit (A+i) m then (1 : ℕ) else 0) = count i := by
      unfold count
      rw [Finset.card_eq_sum_ite (Finset.filter_subset (hit (A+i)) (Finset.Ico 1 H))]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases yes : hit (A+i) m <;> simp [Finset.mem_filter, hm, yes]
    simpa only [count_at] using lower
  by_contra none
  have small (i : ℕ) (hi : i ∈ Finset.range H) : 2*count i ≤ J-1 := by
    have hiH := Finset.mem_range.mp hi
    by_contra tooLarge
    apply none
    refine ⟨A+i, by omega, ?_, ?_⟩
    · change A+i < A+H
      omega
    · change J ≤ 2*count i
      omega
  have upper : (∑ i ∈ Finset.range H, 2*count i) ≤ H*(J-1) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range H, (J-1) := Finset.sum_le_sum small
      _ = H*(J-1) := by simp
  rw [Finset.mul_sum] at total
  have lt : H*(J-1) < J*H := by
    rw [Nat.mul_comm J H]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos J)
  exact (not_lt_of_ge (total.trans upper)) lt

end MathFleetW21Rule30
