import Common
namespace W40SeedUnion
open W40MaskTrie

/-- Combine the facts of two independently populated ranges of geometric cases. -/
def join : Trie → Trie → Trie
  | .empty, b => b
  | a, .empty => a
  | .node x l r, .node y m n => .node (x ||| y) (join l m) (join r n)

theorem get_join (a b : Trie) (key : Nat) :
    get (join a b) key = get a key ||| get b key := by
  induction a generalizing b key with
  | empty => simp [join,W40MaskTrie.get]
  | node x l r il ir =>
    cases b with
    | empty => simp [join,W40MaskTrie.get]
    | node y m n =>
      cases key with
      | zero => rfl
      | succ k =>
        simp only [join,W40MaskTrie.get]
        split
        · exact il _ _
        · exact ir _ _

theorem good_join {v : Nat → Bool} {r : Nat} {a b : Trie}
    (left : Good v r a) (right : Good v r b) : Good v r (join a b) := by
  intro l hit
  rw [get_join,Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (left l) (right l)
end W40SeedUnion
#print axioms W40SeedUnion.good_join
