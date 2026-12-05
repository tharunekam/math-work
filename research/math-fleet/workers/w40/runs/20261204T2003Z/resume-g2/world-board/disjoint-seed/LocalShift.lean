import Intervals
namespace W40DisjointSeed
open W40MaskTrie W40PackedBoard W40SharedWorlds W40TrieSeed

/-- Relocate every populated signed-literal column by the same number of worlds. -/
def shiftTrie (offset : Nat) : Trie → Trie
  | .empty => .empty
  | .node n a b => .node (n <<< offset) (shiftTrie offset a) (shiftTrie offset b)

theorem get_shift (offset : Nat) (t : Trie) (key : Nat) :
    W40MaskTrie.get (shiftTrie offset t) key = (W40MaskTrie.get t key <<< offset) := by
  induction t generalizing key with
  | empty => simp [shiftTrie,W40MaskTrie.get]
  | node n a b ha hb =>
    cases key with
    | zero => rfl
    | succ k =>
      simp only [shiftTrie,W40MaskTrie.get]
      split
      · exact ha _
      · exact hb _

theorem fit_shift (v : Nat → Bool) (world base offset : Nat) (c : Region) :
    Fits v c (offset+base) (offset+world) ↔ Fits v c base world := by
  simp only [Fits,Nat.add_assoc,Nat.add_lt_add_iff_left,Nat.add_le_add_iff_left,Nat.add_left_cancel_iff]

theorem allFit_shift (v : Nat → Bool) (world base offset : Nat) (xs : List Region) :
    AllFit v (offset+world) (offset+base) xs ↔ AllFit v world base xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons c cs ih => simp only [AllFit,Nat.add_assoc,fit_shift,ih]

def shiftPiece {i n span : Nat} (base width : Nat) (p : Piece i n 0 span)
    (cache : {t : Trie // shiftTrie base p.board.bits = t}) : Piece i n base span where
  board := ⟨width,cache.val⟩
  span_eq := p.span_eq
  good := by
    intro v world legal lit bit
    change (get cache.val (W40MaskTrie.key lit)).testBit world = true at bit
    rw [← cache.property,get_shift,Nat.testBit_shiftLeft,Bool.and_eq_true] at bit
    have before : base ≤ world := of_decide_eq_true bit.1
    have oldLegal : AllFit v (world-base) 0 (slice i n) := by
      apply (allFit_shift v (world-base) 0 base _).mp
      simpa [Nat.add_sub_of_le before] using legal
    exact p.good v (world-base) oldLegal lit bit.2

end W40DisjointSeed
#print axioms W40DisjointSeed.shiftPiece
