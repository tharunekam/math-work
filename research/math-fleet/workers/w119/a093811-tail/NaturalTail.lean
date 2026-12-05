import Init

namespace OMA.A093811Tail.NatEstimate

/-- The sum on the first `count` indices starting at `first`. -/
def blockSum (band : Nat → Nat) (first : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => blockSum band first count + band (first + count)

/-- Summing the local inequalities telescopes the reserve at the next index. -/
theorem telescope (band reserve : Nat → Nat) (first count : Nat)
    (h : ∀ i < count, 2 * band (first+i) ≤ 13 * reserve (first+i) ∧
      9 * reserve (first+i+1) = 5 * reserve (first+i)) :
    8 * blockSum band first count + 117 * reserve (first+count) ≤ 117 * reserve first := by
  induction count with
  | zero => simp [blockSum]
  | succ count ih =>
    have prev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨price, ratio⟩ := h count (Nat.lt_succ_self _)
    rw [blockSum, Nat.mul_add, Nat.add_succ]
    change 8 * blockSum band first count + 8 * band (first + count) +
      117 * reserve (first + count + 1) ≤ 117 * reserve first
    omega

/-- The weights form an exact common ratio when their denominator is cleared. -/
def weight (K d : Nat) : Nat := 5^d * 9^(K-d)

theorem weight_step {K d : Nat} (h : d < K) : 9 * weight K (d+1) = 5 * weight K d := by
  have hk : K-d = (K-(d+1))+1 := by omega
  unfold weight
  rw [hk, Nat.pow_succ, Nat.pow_succ]
  ac_rfl

theorem band_clear {K d b : Nat} (hd : d ≤ K)
    (hb : 2 * 9^d * b ≤ 13 * 5^d * 9^K) : 2 * b ≤ 13 * weight K d := by
  have hK : K = d + (K-d) := by omega
  have hp : 9^K = 9^d * 9^(K-d) := by
    conv => lhs; rw [hK, Nat.pow_add]
  rw [hp] at hb
  apply Nat.le_of_mul_le_mul_left (c := 9^d)
  · calc
      9^d*(2*b) = 2*9^d*b := by ac_rfl
      _ ≤ _ := hb
      _ = 9^d*(13*weight K d) := by unfold weight; ac_rfl
  · exact Nat.pow_pos (by decide)


theorem block_bound {K first count : Nat} (band : Nat → Nat) (hmax : first+count ≤ K)
    (h : ∀ i<count, 2*9^(first+i)*band (first+i) ≤ 13*5^(first+i)*9^K) :
    8*blockSum band first count ≤ 117*weight K first := by
  have hs := telescope band (weight K) first count (by
    intro i hi
    exact ⟨band_clear (by omega) (h i hi),weight_step (by omega)⟩)
  omega

theorem tail_at_nine {K total R : Nat} (hk : 9 ≤ K)
    (hs : 8*total ≤ 117*weight K 9) (hr : 1000*R ≤ 9^K) :
    1000*(total+R) < 81*9^K := by
  have hk' : 9+(K-9) = K := by omega
  have hp : 9^K = 387420489 * 9^(K-9) := by
    calc
      _ = 9^(9+(K-9)) := congrArg (fun a : Nat => 9^a) hk'.symm
      _ = _ := by rw [Nat.pow_add]
  change 8*total ≤ 117*(1953125*9^(K-9)) at hs
  have pos : 0 < 9^(K-9) := Nat.pow_pos (by decide)
  omega

theorem tail_at_two {K total : Nat} (hk : 2 ≤ K) (hs : 8*total ≤ 117*weight K 2) :
    total ≤ 5 * 9^K := by
  have hk' : 2+(K-2) = K := by omega
  have hp : 9^K = 81 * 9^(K-2) := by
    calc
      _ = 9^(2+(K-2)) := congrArg (fun a : Nat => 9^a) hk'.symm
      _ = _ := by rw [Nat.pow_add]
  change 8*total ≤ 117*(25*9^(K-2)) at hs
  omega

end OMA.A093811Tail.NatEstimate
