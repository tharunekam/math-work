import BasisWidth

namespace Erdos28.DigitProgram
open Erdos28.Rectangle

/-- A power-law lower bound on the width, with the cardinality of the block
alphabet left variable. The number of blocks equals log2(M)+d. -/
theorem widthPower {B W M : Nat} (pos : 0 < B) (A : Nat → Prop) (lo : Nat)
    (basis : ∀ t, lo ≤ t → ∃ x y, A x ∧ A y ∧ x + y = t)
    (p : Program) (good : valid B p) (start d : Nat)
    (blocks : M.log2+d = layers p+1) (large : 2*lo ≤ B^(layers p+1))
    (complete : ∀ x, x < B^(layers p+1) → A x → runs B W p start x)
    (cap : Bounded (runs B W p start) M) :
    B^d ≤ 2^(M.log2+1)*M*(W^layers p)^2 := by
  let s := M.log2
  let c := (W^layers p)^2
  have upper := basisWidth pos A lo (B^(layers p+1)) basis p good start complete cap
  have doubled : B^(layers p+1) ≤ 2*(c*((2*B-1)^s*M)) := by
    change B^(layers p+1)-lo ≤ c*((2*B-1)^s*M) at upper
    omega
  have single : (2*B-1)^s ≤ 2^s*B^s := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have h : B^s * B^d ≤ B^s * (2^(s+1)*M*c) := calc
    B^s*B^d = B^(layers p+1) := by rw [← Nat.pow_add, blocks]
    _ ≤ 2*(c*((2*B-1)^s*M)) := doubled
    _ ≤ 2*(c*((2^s*B^s)*M)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ single))
    _ = B^s*(2^(s+1)*M*c) := by rw [Nat.pow_succ 2 s]; ac_rfl
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos pos)

#print axioms widthPower
end Erdos28.DigitProgram
