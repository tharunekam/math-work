import PrimeRank

namespace A257926Finite.Legendre

/-- New multiples removed by a consecutive group of primes. Each summand can be
    evaluated independently of the count before the group. -/
def windowLoss (small : ℕ → ℕ) (x start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => windowLoss small x start n +
      evalPhi cutoff wheel small 200000 (start+n) (x / cutoff (start+n+1))

theorem window_join (small : ℕ → ℕ) (x start m n : ℕ) :
    windowLoss small x start (m+n) =
      windowLoss small x start m + windowLoss small x (start+m) n := by
  induction n with
  | zero => simp [windowLoss]
  | succ n ih =>
    rw [Nat.add_succ, windowLoss, windowLoss small x (start+m) (n+1), ih]
    simp only [Nat.add_assoc]

theorem window_correct {small : ℕ → ℕ} (hs : ∀ n < 200000, small n = n.primeCounting)
    (x start n : ℕ) (hbound : start+n ≤ 1867) :
    phi x (cutoff start) = phi x (cutoff (start+n)) + windowLoss small x start n := by
  induction n with
  | zero => simp [windowLoss]
  | succ n ih =>
    have hlt : start+n < 1867 := by omega
    have he := evalPhi_correct wheel_correct cutoff_next hs (start+n)
      (x / cutoff (start+n+1)) hlt.le
    have hp := phi_step (cutoff_next (start+n) hlt) x
    have hprior := ih hlt.le
    rw [Nat.add_succ, windowLoss, he]
    omega

/-- Compute a large prime rank from separately checked groups of removed multiples. -/
theorem at_window {small : ℕ → ℕ} (hs : ∀ n < 200000, small n = n.primeCounting)
    (a x rank loss : ℕ) (hp : x.Prime) (hin : LargeInput a x)
    (hloss : windowLoss small x 0 a = loss)
    (hr : wheel x - loss + small (cutoff a) - 1 = rank) :
    OMA.S_oeis_a257926.prime rank = x := by
  obtain ⟨ha, hx, hd, hq, hcap⟩ := hin
  have h := window_correct hs x 0 a (by omega)
  simp only [Nat.zero_add, hloss, ← wheel_correct] at h
  have hv : phi x (cutoff a) = wheel x - loss := by omega
  have hf := finish hx hd (cutoff_next a ha) hq (hs _ hcap).symm hv
  exact at_inclusive_count hp (hf.trans hr)

end A257926Finite.Legendre
