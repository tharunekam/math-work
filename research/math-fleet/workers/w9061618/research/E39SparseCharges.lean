module
prelude
public import E39WeightedDeletion
import all E39WeightedDeletion

public section
namespace E39SparseCharges

open E39WeightedDeletion

/-- A budget for a finite sequence whose nonempty bins are separated by at least
`gap` binary places. Empty bins may occur anywhere. Both the scale of the
original charge and the geometric denominator are retained as integers. -/
theorem sparse_sum (charge bits : Nat → Nat) (scale cap gap : Nat)
    (separated : ∀ i j, i < j → charge i ≠ 0 → charge j ≠ 0 → bits i + gap ≤ bits j)
    (n last : Nat)
    (bounded : ∀ i, i < n → charge i ≠ 0 →
      bits i + gap ≤ last ∧ charge i * scale ≤ cap * 2^(bits i)) :
    (2^gap-1) * (chargeSum charge n * scale) ≤ cap * 2^last := by
  induction n generalizing last with
  | zero => simp [chargeSum]
  | succ n ih =>
    by_cases empty : charge n = 0
    · rw [chargeSum,empty,Nat.add_zero]
      exact ih last (fun i hi h => bounded i (Nat.lt_trans hi (Nat.lt_succ_self _)) h)
    · obtain ⟨terminal,localBound⟩ := bounded n (Nat.lt_succ_self n) empty
      have earlier := ih (bits n) (fun i hi active =>
        ⟨separated i n hi active empty,
         (bounded i (Nat.lt_trans hi (Nat.lt_succ_self _)) active).2⟩)
      let weight := cap * 2^(bits n)
      have scale_id : weight + (2^gap-1)*weight = 2^gap*weight := by
        calc
          weight + (2^gap-1)*weight = (1+(2^gap-1))*weight := by
            rw [Nat.add_mul,Nat.one_mul]
          _ = _ := by
            have pos : 0 < 2^gap := Nat.pow_pos (by decide : 0 < 2)
            rw [show 1+(2^gap-1)=2^gap by omega]
      rw [chargeSum,Nat.add_mul,Nat.mul_add]
      calc
        _ ≤ weight + (2^gap-1)*weight := Nat.add_le_add earlier
          (Nat.mul_le_mul_left _ localBound)
        _ = 2^gap*weight := scale_id
        _ = cap * 2^(bits n + gap) := by
          simp only [weight,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) terminal)

/-- Two nested four-bit gaps remove both height-count factors. The sharper
denominator-cleared estimate is kept alongside the convenient integer bound. -/
theorem two_height_budget (charge bits : Nat → Nat) (K : Nat)
    (separated : ∀ i j, i < j → charge i ≠ 0 → charge j ≠ 0 → bits i + 4 ≤ bits j)
    (row_bound : ∀ k, k ≤ K → charge k ≠ 0 →
      bits k ≤ bits K ∧ 15 * charge k ≤ 64 * 2^(bits k)) :
    225 * chargeSum charge (K+1) ≤ 1024 * 2^(bits K) ∧
    chargeSum charge (K+1) ≤ 5 * 2^(bits K) := by
  have sum := sparse_sum charge bits 15 64 4 separated (K+1) (bits K+4) (by
    intro k hk active
    obtain ⟨le,budget⟩ := row_bound k (by omega) active
    exact ⟨by omega,by simpa only [Nat.mul_comm (charge k) 15] using budget⟩)
  rw [Nat.pow_add] at sum
  change 15*(chargeSum charge (K+1)*15) ≤ 64*(2^(bits K)*16) at sum
  omega

end E39SparseCharges

#print axioms E39SparseCharges.sparse_sum
#print axioms E39SparseCharges.two_height_budget
