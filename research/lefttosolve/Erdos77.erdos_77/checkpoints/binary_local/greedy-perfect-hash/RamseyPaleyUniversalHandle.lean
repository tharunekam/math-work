prelude
import RamseyIntegralTensor
import RamseyPaleyCompression
import Init.Data.List.Nat.Range

namespace Erdos77PaleyUniversal

open Erdos77TripleEnergy Erdos77IntegralPacking Erdos77IntegralTensor
open Erdos77PaleyBase Erdos77PaleyCompression

/-- The Gram data for a pentagon with two additional isolated letters. -/
structure Handle where
  row : Nat → Nat → Int
  handle : Nat → Int
  D : Int
  M : Int
  U : Int
  positive : 0<D
  diagonal : ∀ i, i<7 → total 15 (fun j => row i j*row i j)=D
  height : ∀ i, i<7 → total 15 (fun j => handle j*row i j)=D*M
  zero : ∀ i, i<7 → ∀ k, k<7 → smallHit i k=false → total 15 (fun j => row i j*row k j)=0
  length : total 15 (fun j => handle j*handle j)=D*U

private theorem valid_projection (x : Nat) (hx : x∈outside) : project x<7 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp projection_certificate x hx)).1

/-- Every such integer Gram certificate controls all lengths of actual old-edge products. -/
theorem all_lengths (C : Handle) (s n : Nat) (W : Nat → Nat → Nat)
    (valid : ∀ a, a<n → ∀ j, j<s → W a j∈outside)
    (separate : ∀ a, a<n → ∀ b, b<n → a≠b → ∃ j, j<s ∧ hit (W a j) (W b j)=false) :
    (n:Int)*(C.M*C.M)^s ≤ C.U^s := by
  let v (a j : Nat) := C.row (project (W a j))
  let h (_j : Nat) := C.handle
  have orth (a : Nat) (ha : a<n) (b : Nat) (hb : b<n) :
      dot (cube s) (tensor s (v a)) (tensor s (v b)) = if a=b then C.D^s else 0 := by
    rw [tensor_dot]
    by_cases eq : a=b
    · subst b; rw [if_pos rfl, ← prod_constant]
      exact prod_congr (fun j hj => C.diagonal _ (valid_projection _ (valid a ha j hj)))
    · rw [if_neg eq]
      obtain ⟨j,hj,hsep⟩ := separate a ha b hb eq
      apply prod_zero_of_at s j hj
      apply C.zero _ (valid_projection _ (valid a ha j hj)) _ (valid_projection _ (valid b hb j hj))
      cases hp : smallHit (project (W a j)) (project (W b j)) with
      | false => rfl
      | true =>
        have hbad := projection_reflects _ _ (valid a ha j hj) (valid b hb j hj) hp
        simp [hsep] at hbad
  have projection (a : Nat) (ha : a<n) :
      dot (cube s) (tensor s h) (tensor s (v a)) = (C.D*C.M)^s := by
    rw [tensor_dot, ← prod_constant]
    exact prod_congr (fun j hj => C.height _ (valid_projection _ (valid a ha j hj)))
  have norm : dot (cube s) (tensor s h) (tensor s h) = (C.D*C.U)^s := by
    rw [tensor_dot, ← prod_constant]
    exact prod_congr (fun _ _ => C.length)
  have pos : 0 < C.D^s := Int.pow_pos C.positive
  have raw := orthogonal_handle_count (cube s) n (fun a => tensor s (v a)) (tensor s h)
    (C.D^s) ((C.D*C.M)^s) ((C.D*C.U)^s) pos orth projection norm
  rw [Int.mul_pow, Int.mul_pow] at raw
  rw [Int.mul_pow]
  apply Decidable.byContradiction
  intro bad
  have hlt : C.U^s < (n:Int)*(C.M^s*C.M^s) := by omega
  have hh := Int.mul_lt_mul_of_pos_left hlt (Int.mul_pos pos pos)
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at raw hh
  omega

end Erdos77PaleyUniversal
#print axioms Erdos77PaleyUniversal.all_lengths
