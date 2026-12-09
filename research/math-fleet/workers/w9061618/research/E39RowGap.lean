module
prelude
public import E39GapDeletion

public section
namespace E39RowGap
open E39WeightedDeletion E39GapDeletion

/-- Count the actual records removed at all widths. A ninety-six-bit
increase between consecutive active widths gives the finite geometric
factor without any rounding or division. -/
theorem total_at_gap96 {α : Type} (rows : Nat → List α) (bits : Nat → Nat)
    (first cap K : Nat) (inactive : ∀ k < first, (rows k).length = 0)
    (local_bound : ∀ k ≤ K, (rows k).length ≤ cap * 2^(bits k))
    (rise : ∀ k, first ≤ k → bits k + 96 ≤ bits (k+1)) :
    (2^96-1) * ((List.range (K+1)).flatMap rows).length + cap ≤
      cap * 2^(bits K+96) := by
  rw [actual_size]
  exact geometric_gap (fun k => (rows k).length) bits first cap K 96 inactive local_bound rise

/-- An individual height may use its own smaller factor. Bounding that
factor by its terminal value only once keeps the geometric denominator. -/
theorem total_with_linear_factor {α : Type} (rows : Nat → List α)
    (bits : Nat → Nat) (first factor K : Nat)
    (inactive : ∀ k < first, (rows k).length = 0)
    (local_bound : ∀ k ≤ K, (rows k).length ≤ (factor*(k+1))*2^(bits k))
    (rise : ∀ k, first ≤ k → bits k + 96 ≤ bits (k+1)) :
    (2^96-1) * ((List.range (K+1)).flatMap rows).length + factor*(K+1) ≤
      (factor*(K+1)) * 2^(bits K+96) := by
  apply total_at_gap96 rows bits first (factor*(K+1)) K inactive _ rise
  intro k hk
  exact Nat.le_trans (local_bound k hk)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)))

end E39RowGap
#print axioms E39RowGap.total_at_gap96
#print axioms E39RowGap.total_with_linear_factor
