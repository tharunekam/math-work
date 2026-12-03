import MO485909Defs

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

theorem sequence_pair (j : ℕ) (k : Fin (2 ^ j)) :
    sequence (Nat.pair j k.val) = row j k := by
  unfold sequence
  rw [Nat.unpair_pair]
  exact dif_pos k.isLt

/-- Every bounded set of stages contributes only finitely many terms. -/
theorem eventually_sequence_stage_ge (J : ℕ) :
    ∀ᶠ n in atTop, sequence n = 0 ∨ J ≤ (Nat.unpair n).1 := by
  filter_upwards [eventually_ge_atTop (Nat.pair J (2 ^ J))] with n hn
  by_cases h : (Nat.unpair n).2 < 2 ^ (Nat.unpair n).1
  · right
    by_contra hJ
    have hj : (Nat.unpair n).1 < J := Nat.lt_of_not_ge hJ
    have hk : (Nat.unpair n).2 < 2 ^ J :=
      h.trans_le (pow_le_pow_right₀ (by norm_num) hj.le)
    have hpair := (Nat.pair_lt_pair_left (Nat.unpair n).2 hj).trans
      (Nat.pair_lt_pair_right J hk)
    rw [Nat.pair_unpair] at hpair
    exact (not_lt_of_ge hn) hpair
  · left
    simp [sequence, h]

end OMA.S_mo_485909
