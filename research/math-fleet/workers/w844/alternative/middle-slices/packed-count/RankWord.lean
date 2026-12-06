import OMAReductions.W844PackedCount

/-! For carry-free field counts of a binary sieve mask, division by `2^w-1`
writes all proper suffix sums into the fields of one natural number. A field
lookup then recovers the sum beyond any complete group. -/

namespace W844.PackedCount.RankWord

private theorem step {B z : ℕ} (hb : 1 < B)
    (hsmall : z % B + (z / B) % (B-1) < B-1) :
    z / (B-1) = (z/B) % (B-1) + B * ((z/B)/(B-1)) := by
  let a := z % B
  let t := z / B
  let r := t % (B-1)
  let q := t / (B-1)
  have base : (B-1)+1 = B := Nat.sub_add_cancel (by omega)
  have split : a+B*t = z := Nat.mod_add_div _ _
  have rest : r+(B-1)*q = t := Nat.mod_add_div _ _
  have rebuilt : z = (a+r)+(B-1)*(r+B*q) := by
    rw [← split, ← rest, ← base]
    simp only [Nat.add_sub_cancel] <;> ring
  change z/(B-1) = r+B*q
  rw [rebuilt, Nat.add_mul_div_left _ _ (by omega : 0 < B-1),
    Nat.div_eq_of_lt hsmall, Nat.zero_add]

def suffixWord (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, z => digitSum w k (z/2^w) + 2^w * suffixWord w k (z/2^w)

/-- `z/(2^w-1)` computes all proper suffix sums at once. -/
theorem suffixWord_eq {w : ℕ} (hw : 0 < w) (k z : ℕ)
    (hz : z < (2^w)^k) (small : digitSum w k z < 2^w-1) :
    suffixWord w k z = z / (2^w-1) := by
  induction k generalizing z with
  | zero =>
    have zz : z = 0 := by simpa using hz
    subst z
    simp [suffixWord]
  | succ k ih =>
    have hq : z/2^w < (2^w)^k :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).2 (by simpa [pow_succ] using hz)
    change z % 2^w + digitSum w k (z/2^w) < 2^w-1 at small
    have tail : digitSum w k (z/2^w) < 2^w-1 := by omega
    have r : (z/2^w) % (2^w-1) = digitSum w k (z/2^w) :=
      Eq.trans (digits_mod hw k (z/2^w) hq) (Nat.mod_eq_of_lt tail)
    rw [step (Nat.one_lt_two_pow (Nat.ne_of_gt hw)) (by simpa only [r] using small), r, suffixWord, ih _ hq tail]

/-- Reading field i of the packed suffixes gives the remaining digit sum after i+1 fields. -/
theorem get_suffix {w : ℕ} (hw : 0 < w) (k i z : ℕ) (hi : i < k)
    (small : digitSum w k z < 2^w-1) :
    (suffixWord w k z / (2^w)^i) % (2^w) =
      digitSum w (k-(i+1)) (z/(2^w)^(i+1)) := by
  induction i generalizing k z with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      change z % 2^w + digitSum w k (z/2^w) < 2^w-1 at small
      have tail : digitSum w k (z/2^w) < 2^w := by omega
      simp only [suffixWord, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt tail, Nat.zero_add, pow_one, Nat.add_sub_cancel]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      change z % 2^w + digitSum w k (z/2^w) < 2^w-1 at small
      have tail : digitSum w k (z/2^w) < 2^w-1 := by omega
      have tb : digitSum w k (z/2^w) < 2^w := by omega
      have quotient : suffixWord w (k+1) z / 2^w = suffixWord w k (z/2^w) := by
        rw [suffixWord, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt tb, Nat.zero_add]
      have shift (a : ℕ) : a/(2^w)^(i+1) = (a/2^w)/(2^w)^i := by
        rw [Nat.div_div_eq_div_mul, pow_succ' (2^w) i]
      have shift' : (z/2^w)/(2^w)^(i+1) = z/(2^w)^((i+1)+1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ' (2^w) (i+1)]
      rw [shift, quotient, ih k _ (by omega) tail, shift',
        show k+1-((i+1)+1) = k-(i+1) by omega]

theorem quotient_suffix {w : ℕ} (hw : 0 < w) (k i z : ℕ) (hi : i < k)
    (hz : z < (2^w)^k) (small : digitSum w k z < 2^w-1) :
    (z/(2^w-1)/(2^w)^i) % (2^w) =
      digitSum w (k-(i+1)) (z/(2^w)^(i+1)) := by
  rw [← suffixWord_eq hw k z hz small]
  exact get_suffix hw k i z hi small

end W844.PackedCount.RankWord

#print axioms W844.PackedCount.RankWord.quotient_suffix
