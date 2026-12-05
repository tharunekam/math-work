import Common

namespace W40TrieSeed
open W40PackedBoard W40SharedWorlds W40Joint

def slice (offset count : Nat) := (List.range count).map fun j => regionAt (offset+j)

theorem slice_join (i n m : Nat) : slice i (n+m) = slice i n ++ slice (i+n) m := by
  simp [slice,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem size_join (xs ys : List Region) : size (xs ++ ys) = size xs + size ys := by
  induction xs with
  | nil => simp [size]
  | cons x xs ih => simp [size,ih,Nat.add_assoc]

theorem populate_join (xs ys : List Region) (base : Nat) (b : Board) :
    populate (xs ++ ys) base b = populate ys (base+size xs) (populate xs base b) := by
  induction xs generalizing base b with
  | nil => simp [populate,size]
  | cons x xs ih => simp only [List.cons_append,populate,size,ih,Nat.add_assoc]

structure Prefix (regions width : Nat) where
  worlds : Nat
  board : Board
  worlds_eq : size (slice 0 regions) = worlds
  board_eq : populate (slice 0 regions) 0 ⟨width,.empty⟩ = board

def empty (width : Nat) : Prefix 0 width := ⟨0,⟨width,.empty⟩,rfl,rfl⟩

def extend {n width : Nat} (prev : Prefix n width) (m cnt : Nat)
    (amount : size (slice n m) = cnt)
    (cache : {b : Board // populate (slice n m) prev.worlds prev.board = b}) :
    Prefix (n+m) width where
  worlds := prev.worlds + cnt
  board := cache.val
  worlds_eq := by
    rw [slice_join, Nat.zero_add, size_join, prev.worlds_eq, amount]
  board_eq := by
    rw [slice_join, Nat.zero_add, populate_join, Nat.zero_add, prev.worlds_eq, prev.board_eq]
    exact cache.property

end W40TrieSeed
#print axioms W40TrieSeed.extend
