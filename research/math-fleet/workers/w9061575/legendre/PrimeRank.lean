import PrimeIndex
import Eval
import WheelData
import RankCutoffs

namespace A257926Finite.Legendre

open OMA.S_oeis_a257926

theorem at_inclusive_count {rank p : ℕ} (hp : p.Prime) (h : p.primeCounting = rank) :
    prime rank = p := by
  apply prime_at_of_count hp
  change Nat.count Nat.Prime (p + 1) = rank at h
  rw [Nat.count_succ, if_pos hp] at h
  omega

abbrev LargeInput (a x : ℕ) :=
  a < 1867 ∧ 0 < x ∧ cutoff a ≤ x ∧ x < cutoff (a+1) ^ 2 ∧ cutoff a < 200000

/-- Rank a prime using an evaluated Legendre recurrence on the certified cutoff table. -/
theorem at_large {small : ℕ → ℕ}
    (hs : ∀ n < 200000, small n = n.primeCounting) (a x rank : ℕ)
    (hp : x.Prime) (hin : LargeInput a x)
    (hv : evalPhi cutoff wheel small 200000 a x + small (cutoff a) - 1 = rank) :
    prime rank = x := by
  obtain ⟨ha, hx, hd, hq, hcap⟩ := hin
  have he := evalPhi_correct wheel_correct cutoff_next hs a x ha.le
  have hf := finish hx hd (cutoff_next a ha) hq (hs _ hcap).symm he.symm
  exact at_inclusive_count hp (hf.trans hv)

end A257926Finite.Legendre
