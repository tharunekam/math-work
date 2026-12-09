import QueueOccupationRow

noncomputable section
namespace WastlundQueueDeathFlux
open WastlundQueueOccupationRow

/-- Death count is the number of particle births minus the number of survivors. -/
def mass (m n k : ℕ) (z : ℂ) (i d : ℕ) : ℂ :=
  if d ≤ i then stages m n k z i (i-d) else 0

theorem survivor_flux {m n k i r : ℕ} {z : ℂ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hr : r < i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    rate (m-(i+1)) (price n k (i+1) z) r * stages m n k z (i+1) (r+1) =
      ((m-(i+1):ℕ):ℂ)*stages m n k z i r+
      ((r:ℂ)+1+1)*stages m n k z (i+1) (r+1+1) := by
  let a : ℂ := ((m-(i+1):ℕ):ℂ)
  let t := price n k (i+1) z
  let U := unscaled m n k z (i+1)
  have h := stageFlow (i:=i+1) (r:=r) hk hm hn hi hr hz
  change rate (m-(i+1)) t r*U r=stages m n k z i r+((r:ℂ)+1+1)*U (r+1) at h
  change rate (m-(i+1)) t r*(a*U r)=a*stages m n k z i r+((r:ℂ)+1+1)*(a*U (r+1))
  linear_combination a*h

theorem absorbing_flux (m n k i : ℕ) (z : ℂ) :
    ((m-(i+1):ℕ):ℂ)*stages m n k z (i+1) 0=stages m n k z (i+1) 1 := rfl

theorem outside_survivors (m n k : ℕ) (z : ℂ) (i r : ℕ) (h : i < r) :
    stages m n k z i r=0 := by
  cases i with
  | zero => simp [stages,show r ≠ 0 by omega]
  | succ i =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [stages,endpoint]
      rw [outside (by omega : i+1 ≤ r)]
      simp

theorem noDeath (m n k i : ℕ) (z : ℂ) (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    ((m:ℂ)-((i:ℂ)+1)*price n k (i+1) z)*mass m n k z (i+1) 0 =
      ((m-(i+1):ℕ):ℂ)*mass m n k z i 0 := by
  have h := survivor_flux (i:=i) (r:=i) hk hm hn hi (by omega) hz
  rw [outside_survivors m n k z (i+1) (i+1+1) (by omega),mul_zero,add_zero] at h
  have e : ((m-(i+1):ℕ):ℂ)+((i:ℂ)+1)=(m:ℂ) := by
    rw [Nat.cast_sub (hi.trans hm),Nat.cast_add,Nat.cast_one]
    ring
  simpa only [mass,Nat.zero_le,if_true,Nat.sub_zero,rate,e] using h

/-- The uniform recurrence for positive death levels, including the corner
with no survivors. No extrapolation from positive survivor count is used. -/
theorem deathFlux {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hd : d+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (((m-(d+1):ℕ):ℂ)-((i-d:ℕ):ℂ)*price n k (i+1) z)*mass m n k z (i+1) (d+1) =
      ((m-(i+1):ℕ):ℂ)*mass m n k z i (d+1)+
      (((i-d:ℕ):ℂ)+1)*mass m n k z (i+1) d := by
  by_cases he : d=i
  · subst d
    simpa [mass] using absorbing_flux m n k i z
  · let r := i-(d+1)
    have hr : r < i+1 := by dsimp [r]; omega
    have er : i-d=r+1 := by dsimp [r]; omega
    have ep : i+1-d=r+1+1 := by dsimp [r]; omega
    have eh : i+1-(d+1)=r+1 := by dsimp [r]; omega
    have ec : m-(i+1)+(r+1)=m-(d+1) := by dsimp [r]; omega
    have ec' : ((m-(i+1):ℕ):ℂ)+((r:ℂ)+1)=((m-(d+1):ℕ):ℂ) := by exact_mod_cast ec
    have h := survivor_flux (i:=i) (r:=r) hk hm hn hi hr hz
    simp only [rate,ec'] at h
    simp only [mass,if_pos hd,if_pos (show d+1 ≤ i by omega),if_pos (show d ≤ i+1 by omega),
      er,eh,ep,Nat.cast_add,Nat.cast_one]
    exact h

end WastlundQueueDeathFlux
