import Union
import SeedChunks

namespace W40DisjointSeed
open W40PackedBoard W40SharedWorlds W40TrieSeed W40Joint

theorem fit_append (v : Nat → Bool) (world base : Nat) (xs ys : List Region) :
    AllFit v world base (xs ++ ys) ↔ AllFit v world base xs ∧
      AllFit v world (base + size xs) ys := by
  induction xs generalizing base with
  | nil => simp [AllFit,size]
  | cons c cs ih =>
    simp only [List.cons_append,AllFit,size,ih,Nat.add_assoc,and_assoc]

structure Piece (offset count base span : Nat) where
  board : Board
  span_eq : size (slice offset count) = span
  good : ∀ v world, AllFit v world base (slice offset count) → Good v world board

def independently (offset count base span width : Nat)
    (span_eq : size (slice offset count) = span)
    (cache : {b : Board // populate (slice offset count) base ⟨width,.empty⟩ = b}) :
    Piece offset count base span where
  board := cache.val
  span_eq := span_eq
  good := by
    intro v world legal
    rw [← cache.property]
    exact populate_good _ _ _ _ _ (W40MaskTrie.empty_good v world) legal

def combine {i n m base nx ny : Nat} (width : Nat)
    (left : Piece i n base nx) (right : Piece (i+n) m (base+nx) ny)
    (cache : {t : W40MaskTrie.Trie // W40SeedUnion.join left.board.bits right.board.bits = t}) :
    Piece i (n+m) base (nx+ny) where
  board := ⟨width,cache.val⟩
  span_eq := by rw [slice_join,size_join,left.span_eq,right.span_eq]
  good := by
    intro v world legal
    rw [slice_join,fit_append,left.span_eq] at legal
    change W40MaskTrie.Good v world cache.val
    rw [← cache.property]
    exact W40SeedUnion.good_join (left.good v world legal.1) (right.good v world legal.2)

theorem all_good {count width : Nat} (p : Piece 0 count 0 width) (v : Nat → Bool) (world : Nat)
    (fit : AllFit v world 0 ((List.range count).map regionAt)) :
    Good v world p.board := by
  apply p.good
  simpa only [slice,Nat.zero_add] using fit

end W40DisjointSeed
#print axioms W40DisjointSeed.fit_append
#print axioms W40DisjointSeed.combine
#print axioms W40DisjointSeed.all_good
