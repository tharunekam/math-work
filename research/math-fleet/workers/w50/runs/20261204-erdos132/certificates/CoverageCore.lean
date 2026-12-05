module
public import Init
public section

/-! An elementary checker for encoded induced-subgraph witnesses, using four
colours and lexicographic upper-triangular edge order. -/
namespace Erdos132.Coverage

/-- Edge positions are numbered from zero. Only `i < j < n` positions matter. -/
@[expose] def edgePos (n i j : Nat) : Nat := i * (2*n-i-1) / 2 + (j-i-1)

/-- Two low-to-high bits per edge. -/
@[expose] def packed (n code : Nat) (i j : Fin n) : Fin 4 :=
  ⟨(code / 4^(edgePos n i.val j.val)) % 4, Nat.mod_lt _ (by decide)⟩

@[expose] def site {m n : Nat} (hn : 0 < n) (word : Nat) (i : Fin m) : Fin n :=
  ⟨((word / 2^(16+4*i.val)) % 16) % n, Nat.mod_lt _ hn⟩

@[expose] def colour (word : Nat) (c : Fin 4) : Fin 4 :=
  ⟨(word / 2^(52+2*c.val)) % 4, Nat.mod_lt _ (by decide)⟩

@[expose] def lower {n : Nat} (i j : Fin n) := if i ≤ j then i else j
@[expose] def upper {n : Nat} (i j : Fin n) := if i ≤ j then j else i

/-- Both maps are injective, and every unordered edge has the advertised colour. -/
@[expose] def Valid (m n : Nat) (hn : 0 < n) (small large word : Nat) : Prop :=
  (∀ i j : Fin m, site hn word i = site hn word j → i = j) ∧
  (∀ i j : Fin 4, colour word i = colour word j → i = j) ∧
  (∀ i j : Fin m, i ≠ j →
    packed n large (lower (site hn word i) (site hn word j)) (upper (site hn word i) (site hn word j)) =
    colour word (packed m small (lower i j) (upper i j)))

instance (m n : Nat) (hn : 0 < n) (small large word : Nat) :
    Decidable (Valid m n hn small large word) := by unfold Valid; infer_instance

end Erdos132.Coverage
