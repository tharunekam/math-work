module
public import HereditaryColourCore
public section

namespace Erdos132.HereditaryColour

/-- Digits of the upper triangle appear in lexicographic order, least significant first. -/
@[expose] def pos (n i j : Nat) : Nat := i*(2*n-i-1)/2 + (j-i-1)

@[expose] def packed {k : Nat} (hk : 0 < k) (n word : Nat) : Graph n k :=
  fun i j => ⟨word / k^(pos n i.val j.val) % k, Nat.mod_lt _ hk⟩

structure Shape where
  size : Nat
  word : Nat
  deriving DecidableEq, Repr

/-- A leaf names a shape and gives the maps taking it into the current row.
Site map entry i is the i-th base-16 digit. Colour map entries use base 8. -/
structure Leaf where
  shape : Nat
  sites : Nat
  colours : Nat
  deriving DecidableEq, Repr

inductive Node where
  | stop (leaf : Leaf)
  | split (firstChild : Nat)
  | invalid
  deriving Repr

@[expose] def sitesOf (n w : Nat) {m : Nat} (i : Fin m) : Fin (n+1) :=
  ⟨w / 16^i.val % 16 % (n+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

@[expose] def coloursOf {k : Nat} (hk : 0 < k) (w : Nat) (i : Fin k) : Fin k :=
  ⟨w / 8^i.val % 8 % k, Nat.mod_lt _ hk⟩

@[expose] def leafCheck {n k : Nat} (hk : 0 < k) (bank : Array Shape)
    (root : Graph n k) (w : Word k) (leaf : Leaf) : Bool :=
  match bank[leaf.shape]? with
  | none => false
  | some shape => decide (PartialValid (packed hk shape.size shape.word) root w
      (sitesOf n leaf.sites) (coloursOf hk leaf.colours))

/-- The finite fuel bounds the number of remaining sites, including for malformed
cyclic or out-of-bounds tables. All k outgoing colours are mandatory at a split. -/
@[expose] def treeCheck {n k : Nat} (hk : 0 < k) (bank : Array Shape) (root : Graph n k)
    (nodes : Array Node) : Nat → Nat → Word k → Bool
  | 0, addr, w =>
    match nodes[addr]? with
    | some (.stop leaf) => leafCheck hk bank root w leaf
    | _ => false
  | fuel+1, addr, w =>
    match nodes[addr]? with
    | some (.stop leaf) => leafCheck hk bank root w leaf
    | some (.split first) =>
      (List.finRange k).all (fun c => treeCheck hk bank root nodes fuel (first+c.val) (w++[c]))
    | _ => false

@[expose] def Matches {n k : Nat} (hk : 0 < k) (bank : Array Shape) (graph : Graph n k) : Prop :=
  ∃ (idx : Nat) (shape : Shape), bank[idx]? = some shape ∧
    ∃ (v : Fin shape.size → Fin n) (c : Fin k → Fin k),
      Valid (packed hk shape.size shape.word) graph v c

theorem leaf_sound {n k} {hk : 0 < k} {bank : Array Shape} {root : Graph n k}
    {w : Word k} {leaf : Leaf} (ok : leafCheck hk bank root w leaf = true) :
    ∀ r, Agrees r w → Matches hk bank (fullEdge root r) := by
  intro r hw
  cases e : bank[leaf.shape]? with
  | none => simp [leafCheck,e] at ok
  | some shape =>
    have cert : PartialValid (packed hk shape.size shape.word) root w
        (sitesOf n leaf.sites) (coloursOf hk leaf.colours) :=
      of_decide_eq_true (by simpa only [leafCheck,e] using ok)
    exact ⟨leaf.shape,shape,e,sitesOf n leaf.sites,coloursOf hk leaf.colours,persistent cert r hw⟩

theorem tree_sound {n k} {hk : 0 < k} {bank : Array Shape} {root : Graph n k}
    {nodes : Array Node} (fuel addr : Nat) (w : Word k)
    (ok : treeCheck hk bank root nodes fuel addr w = true) :
    ∀ r, Agrees r w → Matches hk bank (fullEdge root r) := by
  induction fuel generalizing addr w with
  | zero =>
    cases e : nodes[addr]? with
    | none => simp [treeCheck,e] at ok
    | some node =>
      cases node <;> simp only [treeCheck,e] at ok
      next leaf => exact leaf_sound ok
      all_goals contradiction
  | succ fuel ih =>
    cases e : nodes[addr]? with
    | none => simp [treeCheck,e] at ok
    | some node =>
      cases node <;> simp only [treeCheck,e] at ok
      next leaf => exact leaf_sound ok
      next first =>
        apply branch
        intro c
        exact ih (first+c.val) (w++[c]) (List.all_eq_true.mp ok c (List.mem_finRange c))
      next => contradiction

theorem covered {n k} {hk : 0 < k} {bank : Array Shape} {root : Graph n k}
    {nodes : Array Node} (fuel : Nat) (ok : treeCheck hk bank root nodes fuel 0 [] = true)
    (r : Row k) : Matches hk bank (fullEdge root r) :=
  tree_sound fuel 0 [] ok r (agree_nil r)

end Erdos132.HereditaryColour
#print axioms Erdos132.HereditaryColour.tree_sound
#print axioms Erdos132.HereditaryColour.covered
