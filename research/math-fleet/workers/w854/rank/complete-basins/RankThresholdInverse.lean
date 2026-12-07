import LeastCrossing
import Basin

/-!
An explicit inverse for a strict prime-rank threshold in the A247824 forward map.
The natural prime index is zero-based. Consequently threshold b≥2 looks up b−2.
-/

namespace W854.RankInverse

open W854.ExactTerminal

def lowerInverse (k b : ℕ) : ℕ :=
  if b ≤ 1 then 1 else max 1 (min b
    ((Nat.nth Nat.Prime (b - 2) + 20868473) / k + 1 - 1322164))

theorem inverse_pos (k b : ℕ) : 0 < lowerInverse k b := by
  unfold lowerInverse
  split
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem inverse_le {k b : ℕ} (bpos : 0 < b) : lowerInverse k b ≤ b := by
  unfold lowerInverse
  split
  · exact bpos
  · exact max_le bpos (min_le_left _ _)

theorem threshold_in_one_step {k b x : ℕ} (kpos : 0 < k) (bpos : 0 < b)
    (cap : b ≤ 1748116320732) (xpos : 0 < x) :
    b ≤ step k x ↔ lowerInverse k b ≤ x := by
  by_cases small : b ≤ 1
  · have one : b = 1 := by omega
    subst b
    rw [lowerInverse, if_pos (show 1 ≤ 1 by decide)]
    exact ⟨fun _ => xpos, fun _ => xpos.trans_le (le_max_left _ _)⟩
  · have index : (b - 1) - 1 = b - 2 := by omega
    let p := Nat.nth Nat.Prime (b - 2)
    have count := rank_crossing_iff_nth (x := argument k x) (m := b - 1) (by omega)
    rw [index] at count
    change Nat.primeCounting' (argument k x) < b - 1 ↔ argument k x ≤ p at count
    have rank : b ≤ Nat.primeCounting' (argument k x) + 1 ↔ p < argument k x := by omega
    have division : (p + 20868473) / k < x + 1322164 ↔ p + 20868473 < k * (x + 1322164) := by
      simpa only [Nat.mul_comm (x + 1322164) k] using
        (Nat.div_lt_iff_lt_mul (x := p + 20868473) (y := x + 1322164) kpos)
    have boundary : p < argument k x ↔ (p + 20868473) / k + 1 - 1322164 ≤ x := by
      unfold argument
      omega
    rw [lowerInverse, if_neg small]
    change b ≤ max x (min 1748116320732 (Nat.primeCounting' (argument k x) + 1)) ↔
      max 1 (min b ((p + 20868473) / k + 1 - 1322164)) ≤ x
    rw [le_max_iff, le_min_iff, max_le_iff, min_le_iff]
    constructor
    · rintro (already | ⟨_, more⟩)
      · exact ⟨xpos, Or.inl already⟩
      · exact ⟨xpos, Or.inr (boundary.mp (rank.mp more))⟩
    · rintro ⟨_, already | more⟩
      · exact Or.inl already
      · exact Or.inr ⟨cap, rank.mpr (boundary.mpr more)⟩

theorem threshold_after_iterations {k t x : ℕ} (kpos : 0 < k) (tpos : 0 < t)
    (cap : t ≤ 1748116320732) (xpos : 0 < x) (n : ℕ) :
    t ≤ (step k)^[n] x ↔ (lowerInverse k)^[n] t ≤ x := by
  induction n generalizing t with
  | zero => exact Iff.rfl
  | succ n ih =>
    calc
      (t ≤ (step k)^[n+1] x) ↔ t ≤ step k ((step k)^[n] x) := by
        rw [Function.iterate_succ_apply']
      _ ↔ lowerInverse k t ≤ (step k)^[n] x :=
        threshold_in_one_step kpos tpos cap (W854.Basin.iterate_positive k n xpos)
      _ ↔ (lowerInverse k)^[n] (lowerInverse k t) ≤ x :=
        ih (t := lowerInverse k t) (inverse_pos k t) ((inverse_le tpos).trans cap)
      _ ↔ (lowerInverse k)^[n+1] t ≤ x := by rw [Function.iterate_succ_apply]

theorem least_positive_start {k t : ℕ} (kpos : 0 < k) (tpos : 0 < t)
    (cap : t ≤ 1748116320732) (n : ℕ) :
    IsLeast {x : ℕ | 0 < x ∧ t ≤ (step k)^[n] x} ((lowerInverse k)^[n] t) := by
  have xpos : 0 < (lowerInverse k)^[n] t := by
    cases n with
    | zero => exact tpos
    | succ n => rw [Function.iterate_succ_apply']; exact inverse_pos _ _
  refine ⟨⟨xpos, (threshold_after_iterations kpos tpos cap xpos n).mpr le_rfl⟩, ?_⟩
  rintro x ⟨positive, hit⟩
  exact (threshold_after_iterations kpos tpos cap positive n).mp hit

end W854.RankInverse

#print axioms W854.RankInverse.threshold_in_one_step
#print axioms W854.RankInverse.threshold_after_iterations
#print axioms W854.RankInverse.least_positive_start
