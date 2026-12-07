import RamseyUniversalityGraphRigidity
import RamseyUniversalityRankScale

namespace Erdos77Universality

/-- Every rank below the growing threshold costs nearly quadratically many
wrong pairs in every graph on the first-moment scale. Both exponents and
the cutoff are exact integers. -/
theorem growing_rank_power_rigidity {V K : Type} [Fintype V] [Nonempty V] [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V K) (k : Nat)
    (large : 2^21≤k) (order : 2^((k-2)/2)≤Fintype.card V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (rank : M.rank < rankScale k) :
    (Fintype.card V)^(16*(k.log2+1)-1) ≤
      (2*discrepancyCount G M+Fintype.card V)^(8*(k.log2+1)) := by
  let b := k.log2+1
  let t := rankScale k
  have kn : k≠0 := by omega
  have kt : k<2^b := (Nat.log2_lt kn).mp (Nat.lt_succ_self _)
  have width := Nat.le_trans (rankScale_width k) (Nat.le_of_lt kt)
  have gap : k*k < 2^(b*2) := by
    rw [Nat.pow_mul,Nat.pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt kt kt
  have E := cliqueFree_matrix_rigidity G M k (2^b) (b*2) t red blue (rankScale_pos k large)
    (Nat.pow_pos (by decide)) kt width gap rank
  let B := (2*t*(2^b)^(2*t))^(b*2)
  let Q := 2*discrepancyCount G M+Fintype.card V
  have E' : (Fintype.card V)^2≤B*Q :=
    Nat.le_trans E (Nat.mul_le_mul_right Q (Nat.sub_le B 1))
  have bp : 0<b := Nat.succ_pos _
  have h := eliminate_agreement_threshold (Fintype.card V) B Q (8*b)
    Fintype.card_pos (Nat.mul_pos (by decide) bp) (rankScale_threshold k _ large order) E'
  simpa only [Nat.mul_assoc] using h

end Erdos77Universality

#print axioms Erdos77Universality.growing_rank_power_rigidity
