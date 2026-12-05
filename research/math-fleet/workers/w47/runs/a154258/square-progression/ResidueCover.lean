module
prelude
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Lemmas
import Init.Omega
import Init.RCases
@[expose] public section
namespace A154258.SquareProgression

/-- Fold all indicated blocks of a bitset onto a common residue coordinate. -/
def foldBits (P m : Nat) : Nat → Nat
  | 0 => P
  | k+1 => foldBits P m k ||| (P >>> (m*(k+1)))

theorem fold_witness {P m k r : Nat} (bit : (foldBits P m k).testBit r = true) :
    ∃ i ≤ k, P.testBit (r+m*i) = true := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,by simpa [foldBits] using bit⟩
  | succ k ih =>
    simp only [foldBits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at bit
    rcases bit with h | h
    · obtain ⟨i,hi,hp⟩ := ih h
      exact ⟨i,Nat.le_trans hi (Nat.le_succ k),hp⟩
    · exact ⟨k+1,Nat.le_refl _,by simpa only [Nat.add_comm] using h⟩

def rotate (m v Q : Nat) : Nat := (Q <<< v) ||| (Q >>> (m-v))

theorem rotate_witness {m v Q r : Nat} (hv : v ≤ m) (hr : r<m)
    (bit : (rotate m v Q).testBit r = true) :
    ∃ j, j < 2*m ∧ Q.testBit j = true ∧ (j+v)%m=r := by
  simp only [rotate,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at bit
  rcases bit with ⟨le,h⟩ | h
  · refine ⟨r-v,by omega,h,?_⟩
    rw [Nat.sub_add_cancel le,Nat.mod_eq_of_lt hr]
  · refine ⟨(m-v)+r,by omega,by simpa only [Nat.add_comm] using h,?_⟩
    rw [show (m-v)+r+v=r+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hr]

def sumResidues (m Q : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | row::rows => rotate m (row.2%m) Q ||| sumResidues m Q rows

theorem sum_witness {m Q r : Nat} {rows : List (Nat × Nat)} (hr : r<m)
    (bit : (sumResidues m Q rows).testBit r = true) :
    ∃ row ∈ rows, ∃ j < 2*m, Q.testBit j = true ∧ (j+row.2)%m=r := by
  induction rows with
  | nil => simp [sumResidues] at bit
  | cons row rows ih =>
    simp only [sumResidues,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with h | h
    · obtain ⟨j,hj,hb,he⟩ := rotate_witness (Nat.le_of_lt (Nat.mod_lt _ (by omega))) hr h
      exact ⟨row,by simp,j,hj,hb,by simpa only [Nat.add_mod_mod] using he⟩
    · obtain ⟨u,hu,j,hj,hb,he⟩ := ih h
      exact ⟨u,by simp [hu],j,hj,hb,he⟩

theorem coverage_bit {V m r : Nat} (hr : r<m)
    (full : V &&& (2^m-1) = 2^m-1) : V.testBit r = true := by
  have h := congrArg (fun z : Nat => z.testBit r) full
  simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hr] using h

end A154258.SquareProgression
#print axioms A154258.SquareProgression.fold_witness
#print axioms A154258.SquareProgression.rotate_witness
#print axioms A154258.SquareProgression.sum_witness
#print axioms A154258.SquareProgression.coverage_bit
