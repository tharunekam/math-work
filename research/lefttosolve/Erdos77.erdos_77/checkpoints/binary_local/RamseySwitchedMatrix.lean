prelude
import RamseyCubeEnum
import RamseyDeletedVertex
import BinarySwitchGram

namespace Erdos77SwitchedMatrix

open Erdos77CubeEnum Erdos77BinarySwitch Erdos77DeletedVertex

def order (t : Nat) := 2^(dim t)
def matrix (t i j : Nat) : Int := entry t (decode (dim t) i) (decode (dim t) j)

theorem decode_injective {n i j : Nat} (hi : i<2^n) (hj : j<2^n)
    (h : decode n i=decode n j) : i=j := by
  have eq := congrArg (encode n) h
  simpa only [encode_decode hi,encode_decode hj] using eq

theorem first_vertex (n : Nat) : decode n 0 = Erdos77Binary.origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pos : 0 < 2^n := Nat.two_pow_pos _
    simp [decode,pos,Erdos77Binary.origin,ih]; rfl

theorem row_sum (t i : Nat) :
    Erdos77TripleEnergy.total (order t) (matrix t i) = (2:Int)^t := by
  change Erdos77TripleEnergy.total (2^(dim t))
    (fun j => entry t (decode (dim t) i) (decode (dim t) j)) = _
  rw [total_decode]
  exact full_row_sum t _

theorem index_gram (t : Nat) {x y : Nat} (hx : x < order t) (hy : y < order t) :
    Erdos77TripleEnergy.total (order t) (fun k => matrix t k x * matrix t k y) =
      if x=y then (order t : Int) else 0 := by
  have trans : Erdos77TripleEnergy.total (order t) (fun k => matrix t k x * matrix t k y) =
      Erdos77Binary.total (dim t) (fun v => entry t (decode (dim t) x) v * entry t (decode (dim t) y) v) := by
    calc
      _ = Erdos77TripleEnergy.total (order t) (fun k => matrix t x k * matrix t y k) := by
        apply Erdos77TripleEnergy.total_congr; intro k _
        unfold matrix
        rw [entry_symm t (decode (dim t) k) (decode (dim t) x),
          entry_symm t (decode (dim t) k) (decode (dim t) y)]
      _ = _ := total_decode (dim t) (fun v => entry t (decode (dim t) x) v * entry t (decode (dim t) y) v)
  rw [trans]
  by_cases h : x=y
  · subst y
    rw [if_pos rfl,full_gram_diag]
    rfl
  · rw [if_neg h]
    exact full_gram_offdiag t _ _ (fun eq => h (decode_injective hx hy eq))

theorem index_triple_square (t i u v : Nat) :
    let h := Erdos77TripleEnergy.correlation (order t) (matrix t) (fun x => matrix t u x*matrix t v x) i
    h*h = (order t : Int) := by
  have eq : Erdos77TripleEnergy.correlation (order t) (matrix t) (fun x => matrix t u x*matrix t v x) i =
      Erdos77Binary.total (dim t) (fun x =>
        entry t (decode (dim t) i) x * entry t (decode (dim t) u) x * entry t (decode (dim t) v) x) := by
    calc
      _ = Erdos77TripleEnergy.total (order t) (fun k => matrix t i k*matrix t u k*matrix t v k) := by
        apply Erdos77TripleEnergy.total_congr; intro k _
        exact (Int.mul_assoc _ _ _).symm
      _ = _ := total_decode (dim t) (fun x => entry t (decode (dim t) i) x * entry t (decode (dim t) u) x * entry t (decode (dim t) v) x)
  dsimp only
  rw [eq]
  exact triple_square t _ _ _

/-- The general orthogonal-table lower bound applies to the actual quadratically
switched binary coloring with the origin and all three pins removed. -/
theorem surviving_pair_cell {t u v : Nat} (large : 3 < order t) (uN : u < order t) (vN : v < order t)
    (uv : u ≠ v) (uz : u ≠ 0) (vz : v ≠ 0) (m : Int) (cut : (m+4)*(m+4) < order t) :
    ∃ k, k < order t ∧ k ≠ u ∧ k ≠ v ∧ k ≠ 0 ∧ ∃ p q r : Int,
      (p=1 ∨ p= -1) ∧ (q=1 ∨ q= -1) ∧ (r=1 ∨ r= -1) ∧
        (order t : Int)-4+m < 8*cell4 (order t) k u v 0 (matrix t) p q r := by
  have root_sq : (2:Int)^t * (2:Int)^t = (order t : Int) := by
    change (2:Int)^t * (2:Int)^t = (2:Int)^(dim t)
    rw [dim_eq,show 2*t=t+t by omega,Int.pow_add]
  apply orthogonal_puncture_cell large uN vN (by omega) uv uz vz (matrix t)
  · intro i _ x _; exact entry_sign t _ _
  · intro x hx y hy; exact index_gram t hx hy
  · rw [row_sum,root_sq]; exact Int.le_refl _
  · rw [row_sum,root_sq]; exact Int.le_refl _
  · exact Int.le_of_eq (index_triple_square t 0 u v)
  · exact cut

end Erdos77SwitchedMatrix

#print axioms Erdos77SwitchedMatrix.first_vertex
#print axioms Erdos77SwitchedMatrix.row_sum
#print axioms Erdos77SwitchedMatrix.index_gram
#print axioms Erdos77SwitchedMatrix.index_triple_square
#print axioms Erdos77SwitchedMatrix.surviving_pair_cell
