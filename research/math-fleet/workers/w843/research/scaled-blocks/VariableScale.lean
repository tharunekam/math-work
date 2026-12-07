import Init.Data.Nat.Lemmas
import Init.Omega

/-! Dyadic scales with a bounded leading coefficient allow a multiplicative
rounding loss of at most (k+1)/k in the logarithm of a prime cutoff. -/

namespace Fleet687.VariableScale

theorem exists_log_window {n k : Nat} (positive : 0 < k) (large : k ≤ n) :
    ∃ b m : Nat, 1 ≤ b ∧ b ≤ 2 * k ∧ n < b * 2^m ∧
      k * (b * 2^m) ≤ (k + 1) * n := by
  let q := n / k
  let m := q.log2
  let t := 2^m
  have qpos : 0 < q := Nat.div_pos_iff.mpr ⟨positive, large⟩
  have tpos : 0 < t := Nat.two_pow_pos _
  have t_le_q : t ≤ q := Nat.log2_self_le (Nat.ne_of_gt qpos)
  have q_lt : q < t * 2 := by
    simpa only [t, m, Nat.pow_succ] using (Nat.lt_log2_self (n := q))
  have unit : k * t ≤ n := by
    calc
      k * t = t * k := Nat.mul_comm _ _
      _ ≤ q * k := Nat.mul_le_mul_right _ t_le_q
      _ ≤ n := Nat.div_mul_le_self _ _
  have upper : n / t < 2 * k := by
    apply (Nat.div_lt_iff_lt_mul tpos).mpr
    calc
      n < t * 2 * k := (Nat.div_lt_iff_lt_mul positive).mp q_lt
      _ = 2 * k * t := by rw [Nat.mul_assoc, Nat.mul_comm t]
  let b := n / t + 1
  refine ⟨b, m, Nat.succ_pos _, Nat.succ_le_of_lt upper, ?_, ?_⟩
  · change n < (n/t+1)*t
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add tpos
  · change k*((n/t+1)*t) ≤ (k+1)*n
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left k (Nat.div_mul_le_self _ _)) unit

theorem exists_cutoff {x k : Nat} (positive : 0 < k) (large : k ≤ x.log2) :
    ∃ b m : Nat, 1 ≤ b ∧ b ≤ 2*k ∧
      x < 2^(b*2^m) ∧ (2^(b*2^m))^k ≤ x^(k+1) := by
  obtain ⟨b,m,bpos,bbound,lo,hi⟩ := exists_log_window positive large
  have xpos : x ≠ 0 := by
    intro zero
    subst x
    simp at large
    omega
  refine ⟨b,m,bpos,bbound,Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide : 0 < 2) lo),?_⟩
  calc
    (2^(b*2^m))^k = 2^((b*2^m)*k) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(x.log2*(k+1)) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by simpa only [Nat.mul_comm k (b*2^m), Nat.mul_comm (k+1) x.log2] using hi)
    _ = (2^x.log2)^(k+1) := Nat.pow_mul _ _ _
    _ ≤ x^(k+1) := Nat.pow_le_pow_left (Nat.log2_self_le xpos) _

/-- With k=16 the top scale's eleventh power is at most the cutoff's twelfth. -/
theorem eleven_le_twelve {B x : Nat} (positive : 0 < x) (bound : B^16 ≤ x^17) :
    B^11 ≤ x^12 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
  calc
    (B^11)^16 = (B^16)^11 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ (x^17)^11 := Nat.pow_le_pow_left bound _
    _ = x^187 := (Nat.pow_mul x 17 11).symm
    _ ≤ x^192 := Nat.pow_le_pow_right positive (by decide)
    _ = (x^12)^16 := Nat.pow_mul x 12 16

#print axioms exists_log_window
#print axioms exists_cutoff
#print axioms eleven_le_twelve

end Fleet687.VariableScale
