module
public import ProfileTables
public section
namespace Erdos132.Coverage.ProfileBitmapTree
open Erdos132.Coverage Erdos132.Coverage.ProfileMask

/-- Assemble the two adjacent half intervals with a single shift. -/
@[expose] def tree (f : Nat → Bool) : Nat → Nat → Nat
  | 0, start => (f start).toNat
  | d+1, start =>
    tree f d start ||| (tree f d (start+2^d) <<< (2^d))

theorem tree_bit (f : Nat → Bool) (d start i : Nat) :
    (tree f d start).testBit i = (decide (i<2^d) && f (start+i)) := by
  induction d generalizing start i with
  | zero =>
    rw [tree,Nat.testBit_bool_toNat]
    cases i <;> simp
  | succ d ih =>
    rw [tree,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih]
    have twice : 2^(d+1) = 2^d+2^d := by rw [Nat.pow_succ,Nat.mul_two]
    by_cases hi : i<2^d
    · have outside : ¬i≥2^d := by omega
      have inside : i < 2^(d+1) := by rw [twice]; omega
      simp [hi,outside,inside]
    · have left : 2^d ≤ i := Nat.le_of_not_lt hi
      have offset : start+2^d+(i-2^d) = start+i := by omega
      have bound : (i-2^d < 2^d) ↔ i<2^(d+1) := by rw [twice]; omega
      simp [hi,left,offset,bound]

theorem tree_column (p : Nat → Nat) (d : Nat) (feature : Feature) :
    tree (fun i => decide (digit (p i) feature.site.val = feature.shade)) d 0 =
      column p (2^d) feature := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [tree_bit,column,bitmap_testBit,Nat.zero_add]

end Erdos132.Coverage.ProfileBitmapTree
#print axioms Erdos132.Coverage.ProfileBitmapTree.tree_column
