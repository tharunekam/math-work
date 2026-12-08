import Init

namespace E138Regularity.Higher

/-- Lower density 2^(-b) loses at most the replacement b ↦ 1063 b+1355
when one coordinate is trimmed. Here B is the negative base-two logarithm
of the small derivative threshold and init counts the initial heavy set. -/
def freimanDensityExponent (B : Nat) : Nat → Nat
  | 0 => 10008*B+10000
  | m+1 => 1063*freimanDensityExponent B m+1355

theorem freiman_exponent_floor (B m : Nat) :
    8*B ≤ freimanDensityExponent B m ∧ 1355 ≤ freimanDensityExponent B m := by
  induction m with
  | zero => simp only [freimanDensityExponent]; omega
  | succ m ih => simp only [freimanDensityExponent]; omega

/-- Even after every coordinate is treated the cost is at most doubly
exponential in k; the registered density increment reserves much more. -/
theorem freiman_exponent_bound (k m : Nat) (hm : m ≤ k) :
    freimanDensityExponent (2^(2*k+8)) m ≤ 2^(13*k+22) := by
  let B := 2^(2*k+8)
  have Bpos : 256 ≤ B := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ 2*k+8 by omega)
  have estimate (j : Nat) : freimanDensityExponent B j ≤ 2^(2*k+22+11*j) := by
    induction j with
    | zero =>
      have split : 2^(2*k+22)=B*16384 := by
        change 2^(2*k+22)=2^(2*k+8)*2^14
        rw [← Nat.pow_add]
      simp only [freimanDensityExponent,Nat.mul_zero,Nat.add_zero,split]
      omega
    | succ j ih =>
      have floor := (freiman_exponent_floor B j).2
      have cost : freimanDensityExponent B (j+1) ≤ 2048*freimanDensityExponent B j := by
        simp only [freimanDensityExponent]
        omega
      refine Nat.le_trans cost (Nat.le_trans (Nat.mul_le_mul_left 2048 ih) ?_)
      have e : 2*k+22+11*(j+1)=11+(2*k+22+11*j) := by omega
      rw [e,Nat.pow_add 2 11 (2*k+22+11*j)]
      exact Nat.le_refl _
  exact Nat.le_trans (estimate m) (Nat.pow_le_pow_right (by decide) (by omega))

theorem freiman_exponent_fits_registered (k m : Nat) (hm : m ≤ k) :
    freimanDensityExponent (2^(2*k+8)) m ≤ 2^(3*2^(k+7)) := by
  apply Nat.le_trans (freiman_exponent_bound k m hm)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.pow_add]
  have one : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
  have kcap : k+1 ≤ 2^k := Nat.lt_two_pow_self
  omega

end E138Regularity.Higher
