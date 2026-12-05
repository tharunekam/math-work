import Combined

namespace W40PrunedCarry
open W40MaskTrie (Trie)
open W40PackedBoard

/-- A replacement is used when a previously empty subtree first gains a node. -/
inductive Edit where
  | keep
  | clear
  | insert (tree : Trie)
  | node (value : Option Nat) (left right : Edit)

def restore (base : Trie) : Edit → Trie
  | .keep => base
  | .clear => .empty
  | .insert t => t
  | .node v l r => .node (v.getD base.value) (restore base.left l) (restore base.right r)

def branch (old new : Nat) (l r : Edit) : Edit :=
  if old = new then
    match l, r with
    | .keep, .keep => .keep
    | _, _ => .node none l r
  else .node (some new) l r

def difference : Trie → Trie → Edit
  | .empty, .empty => .keep
  | .empty, t@(.node _ _ _) => .insert t
  | .node _ _ _, .empty => .clear
  | .node ov ol oright, .node nv nl nr =>
    branch ov nv (difference ol nl) (difference oright nr)

private theorem restore_branch (a b : Nat) (lt rt : Trie) (l r : Edit) :
    restore (.node a lt rt) (branch a b l r) = .node b (restore lt l) (restore rt r) := by
  by_cases e : a = b
  · subst b
    cases l <;> cases r <;> simp [branch,restore,Trie.value,Trie.left,Trie.right]
  · simp [branch,e,restore,Trie.value,Trie.left,Trie.right]

theorem restore_difference (a b : Trie) : restore a (difference a b) = b := by
  induction a generalizing b with
  | empty => cases b <;> rfl
  | node a l r hl hr =>
    cases b with
    | empty => rfl
    | node b l' r' => simp only [difference, restore_branch, hl, hr]

structure Patch where
  width : Nat
  tree : Edit

def patch (base next : Board) : Patch := ⟨next.width, difference base.bits next.bits⟩
def unpack (base : Board) (p : Patch) : Board := ⟨p.width, restore base.bits p.tree⟩

theorem unpack_patch (base next : Board) : unpack base (patch base next) = next := by
  cases next
  simp [unpack,patch,restore_difference]

def changes (rows : List (List Lit)) (mask : Nat) (b : Board) :=
  patch b (sweep rows mask b)

theorem replay_changes (rows : List (List Lit)) (mask : Nat) (b : Board) :
    unpack b (changes rows mask b) = sweep rows mask b := unpack_patch _ _

def carry {rs : List W40SharedWorlds.Region} (old : W40WaveTape.State rs) (page length : Nat)
    (p : {p : Patch // changes ((W40RiceTape.span page length).map W40Joint.read)
        W40WaveTape.mask old.val = p}) : W40WaveTape.State rs :=
  W40WaveTape.advance old page length ⟨unpack old.val p.val, by
    rw [← p.property, replay_changes]⟩

def nonzero : Trie → Nat
  | .empty => 0
  | .node n l r => (if n = 0 then 0 else 1) + nonzero l + nonzero r

/-- The number of signed-column values altered by a generated patch. -/
def columnCount (old : Trie) : Edit → Nat
  | .keep => 0
  | .clear => nonzero old
  | .insert t => nonzero t
  | .node v l r => (if v.isSome then 1 else 0) + columnCount old.left l + columnCount old.right r

end W40PrunedCarry
#print axioms W40PrunedCarry.restore_difference
#print axioms W40PrunedCarry.replay_changes
#print axioms W40PrunedCarry.carry
