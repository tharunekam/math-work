import W51WallDiagonalReadout
import W51WallDiagonalEntropy

/-! At the initial width, the diagonal class gives both the terminal
row and all later observations under the specified wall. This
row-count bound admits every initial row and every wall. -/
namespace W51.WallDiagonalFuture

open W51.ForcedHalf W51.WallCascade W51.WallCascadePhysical
open W51.WallDiagonal W51.WallDiagonalAutomaton W51.WallDiagonalReadout W51.WallDiagonalEntropy

def terminalRows (n : Nat) := (cover n).map output

theorem terminal_count (n : Nat) : (terminalRows n).length*32^n≤428552*63^n := by
  rw [terminalRows,List.length_map]
  exact upper n

theorem terminal_member {w X} (ex : Evolves w X) (n : Nat) (finite : ∀ j, 8+n≤j → X 0 j=false) :
    X (8+n)∈terminalRows n := by
  let k := 7+n
  have size : 8+n=k+1 := by dsimp only [k]; omega
  have q := complete n (tower w X 0 0 (8+n)) (tower_length _ _ _ _ _)
  apply List.mem_map.mpr
  refine ⟨summary w X 0 0 (8+n),q,?_⟩
  have read := decode ex 0 k (fun j hj => finite j (by omega))
  simpa only [Nat.zero_add,size] using read.symm

theorem append_time (w : Nat → Bool) (X : Nat → Nat → Bool) (k : Nat) :
    summary w X 0 0 (k+1)=appendHead (summary w X 0 0 k) (w k,X k 0) := by
  change diagonal (k+1) ((w (0+k),X (0+k) 0)::tower w X 0 0 k)=_
  rw [Nat.zero_add,head]

def iterate (w : Nat → Bool) (start : Nat) (q : List Pair) : Nat → List Pair
  | 0 => q
  | d+1 =>
    let old := iterate w start q d
    appendHead old (w (start+d),parity old)

theorem clock {w X} (ex : Evolves w X) (k : Nat) (finite : ∀ j, k+1≤j → X 0 j=false)
    (d : Nat) :
    let q := summary w X 0 0 (k+1)
    iterate w (k+1) q d=summary w X 0 0 (k+1+d) ∧ X (k+1+d) 0=parity (iterate w (k+1) q d) := by
  have atWall (i : Nat) : X (k+1+i) 0=parity (summary w X 0 0 (k+1+i)) := by
    rw [show k+1+i=(k+i)+1 by omega]
    have h := terminal_bit ex 0 0 (k+i)
    simp only [Nat.zero_add] at h
    rw [finite _ (by omega)] at h
    simpa only [Bool.false_xor] using h
  have track (i : Nat) : iterate w (k+1) (summary w X 0 0 (k+1)) i=summary w X 0 0 (k+1+i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate,ih,show k+1+(i+1)=k+1+i+1 by omega,append_time,atWall i]
  exact ⟨track d,(atWall d).trans (congrArg parity (track d)).symm⟩

#print axioms terminal_count
#print axioms terminal_member
#print axioms append_time
#print axioms clock
end W51.WallDiagonalFuture
