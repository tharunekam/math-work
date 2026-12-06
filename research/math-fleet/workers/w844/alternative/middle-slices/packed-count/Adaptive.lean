import OMAReductions.W844PackedShared

/-! Count shorter W844 sieve slices with four-, eight- or sixteen-bit fields.
A field sum is reduced modulo `2^w-1` only after its actual cardinality is
bounded by the requested slice length. Padding to a full field is harmless. -/

namespace W844.PackedCount

private def fields : ℕ → ℕ → ℕ → ℕ
  | 0, _, z => z
  | d+1, k, z => fastPair (2^d) k (fields d (2*k) z)

private theorem fields_digits (d k z : ℕ) :
    digitSum (2^d) k (fields d k z) = digitSum 1 (2^d*k) z := by
  induction d generalizing k with
  | zero => simp [fields]
  | succ d ih =>
    have width : 2^(d+1) = 2^d + 2^d := by rw [pow_succ, Nat.mul_two]
    rw [fields, fastPair_eq, width, pair_digits (Nat.two_pow_pos d), ih]
    congr 1 <;> ring

private theorem fields_bound (d k z : ℕ) (hz : z < 2^(2^d*k)) :
    fields d k z < (2^(2^d))^k := by
  cases d with
  | zero => simpa [fields] using hz
  | succ d =>
    rw [fields, fastPair_eq, show 2^(d+1) = 2^d + 2^d by rw [pow_succ, Nat.mul_two]]
    exact pair_bound (Nat.two_pow_pos d) k _

/-- `full` is shared throughout the digit-merging passes. -/
private def collect (full : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | d+1, z => sharedStep full (2^(2^d)) (collect full d z)

private theorem collect_eq (d k z : ℕ) :
    collect (2^(2^d*k)-1) d z = fields d k z := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    have h : 2^(d+1)*k = 2^d*(2*k) := by rw [pow_succ]; ring
    have h' : (2^d+2^d)*k = 2^d*(2*k) := by ring
    simp only [collect, fields, h, ih, sharedStep, fastPair, ← pow_mul, h']

private theorem padded_card {n z span : ℕ} (hz : z < 2^n) (cover : n ≤ span) :
    (∑ i ∈ Finset.range span, (z.testBit i).toNat) =
      ((Finset.range n).filter fun i => z.testBit i).card := by
  have same : (Finset.range span).filter (fun i => z.testBit i) =
      (Finset.range n).filter (fun i => z.testBit i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_,h⟩
      refine ⟨?_,h⟩
      by_contra! hi
      have bound := hz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      rw [Nat.testBit_lt_two_pow bound] at h
      exact Bool.noConfusion h
    · rintro ⟨hi,h⟩
      exact ⟨hi.trans_le cover,h⟩
  rw [← same, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases z.testBit i <;> rfl

private def result (d k z : ℕ) : ℕ := collect (2^(2^d*k)-1) d z % (2^(2^d)-1)

private theorem result_eq (d k n z : ℕ) (hz : z < 2^n)
    (cover : n ≤ 2^d*k) (small : n < 2^(2^d)-1) :
    result d k z = ((Finset.range n).filter fun i => z.testBit i).card := by
  have hz' := hz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) cover)
  have r := digits_mod (Nat.two_pow_pos d) k (fields d k z) (fields_bound d k z hz')
  rw [fields_digits, bit_sum, padded_card hz cover] at r
  have limited : ((Finset.range n).filter fun i => z.testBit i).card < 2^(2^d)-1 := by
    have bound : ((Finset.range n).filter fun i => z.testBit i).card ≤ n := by
      simpa only [Finset.card_range] using (Finset.card_filter_le (Finset.range n) (fun i => z.testBit i))
    exact bound.trans_lt small
  unfold result
  rw [collect_eq]
  exact Eq.trans r (Nat.mod_eq_of_lt limited)

/-- Pick the smallest field width that gives an exact full-slice population count. -/
def adaptive (n z : ℕ) : ℕ :=
  if n ≤ 14 then result 2 ((n+3)/4) z
  else if n ≤ 254 then result 3 ((n+7)/8) z
  else if n ≤ 65534 then result 4 ((n+15)/16) z
  else result 5 ((n+31)/32) z

theorem adaptive_eq {n z : ℕ} (hz : z < 2^n) (size : n ≤ 524286) :
    adaptive n z = ((Finset.range n).filter fun i => z.testBit i).card := by
  unfold adaptive
  split_ifs with h4 h8 h16
  · apply result_eq _ _ _ _ hz <;> norm_num <;> omega
  · apply result_eq _ _ _ _ hz <;> norm_num <;> omega
  · apply result_eq _ _ _ _ hz <;> norm_num <;> omega
  · apply result_eq _ _ _ _ hz <;> norm_num <;> omega

end W844.PackedCount

#print axioms W844.PackedCount.adaptive_eq
