import E19CensusInduction

namespace E19IndexedCensus
open E19LayerWitness

/-- A binary address picks a row from a nonempty catalogue. Low bits are
consumed first. At a leaf every remaining address selects that same row. -/
inductive Bank where
  | leaf (model : List Nat)
  | branch (left right : Bank)

def Bank.rows : Bank → List (List Nat)
  | .leaf model => [model]
  | .branch l r => l.rows ++ r.rows

def Bank.atAddress : Bank → Nat → List Nat
  | .leaf model, _ => model
  | .branch l r, addr =>
    if addr % 2 = 0 then l.atAddress (addr / 2) else r.atAddress (addr / 2)

theorem Bank.address_mem (bank : Bank) (address : Nat) : bank.atAddress address ∈ bank.rows := by
  induction bank generalizing address with
  | leaf model => exact List.mem_cons_self
  | branch l r ihL ihR =>
    simp only [Bank.atAddress,Bank.rows,List.mem_append]
    split
    · exact Or.inl (ihL _)
    · exact Or.inr (ihR _)

structure IndexedEdge where
  edge : Edge
  address : Nat

/-- Check the displayed target at its logarithmic-length address. The proof
uses only its membership in the catalogue, so the generator's choice
of addresses carries no mathematical assumption. -/
def indexedValid (parent : List Nat) (bank : Bank) (e : IndexedEdge) : Bool :=
  let child := e.edge.mask :: parent
  let w := width e.edge.order
  child.isPerm e.edge.order && decide (w ≤ 12) &&
    child.all (fun m => decide (m < 2^w)) &&
    (bank.atAddress e.address == reconstruct e.edge.order)

def indexedChecked (parent : List Nat) (bank : Bank) (edges : List IndexedEdge) : Bool :=
  (candidates parent).all (fun m => edges.any (fun e => e.edge.mask == m)) &&
    edges.all (indexedValid parent bank)

theorem valid_of_address {parent : List Nat} {bank : Bank} {e : IndexedEdge}
    (pass : indexedValid parent bank e = true) : valid parent bank.rows e.edge = true := by
  simp only [indexedValid,Bool.and_eq_true,beq_iff_eq] at pass
  simp only [valid,Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨pass.1,pass.2 ▸ bank.address_mem e.address⟩

theorem checked_of_addresses {parent : List Nat} {bank : Bank} {edges : List IndexedEdge}
    (pass : indexedChecked parent bank edges = true) :
    checked parent bank.rows (edges.map IndexedEdge.edge) = true := by
  simp only [indexedChecked, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at pass
  simp only [checked, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · intro m hm
    obtain ⟨e,he,maskEq⟩ := pass.1 m hm
    exact ⟨e.edge,List.mem_map.mpr ⟨e,he,rfl⟩,maskEq⟩
  · intro e he
    obtain ⟨i,member,rfl⟩ := List.mem_map.mp he
    exact valid_of_address (pass.2 i member)

/-- A table for a whole subtree can be assembled from its two child tables. -/
def Transition (previous next : Bank) : Prop :=
  ∀ p ∈ previous.rows, ∃ edges, E19CensusAdvance.regular p = true ∧
    checked p next.rows edges = true

theorem leaf_entry (model : List Nat) (next : Bank) (edges : List IndexedEdge)
    (regularity : E19CensusAdvance.regular model = true)
    (accepted : indexedChecked model next edges = true) : Transition (.leaf model) next := by
  intro p member
  have h : p = model := List.mem_singleton.mp member
  subst p
  exact ⟨_,regularity,checked_of_addresses accepted⟩

theorem branch_entries {l r next : Bank} (left : Transition l next) (right : Transition r next) :
    Transition (.branch l r) next := by
  intro p member
  rcases List.mem_append.mp member with hl | hr
  · exact left p hl
  · exact right p hr

/-- An exact old catalogue and one indexed transition cover the next row of
any original legal family. The bound and linearity come from the input itself. -/
theorem extend_family {old next : Bank} {m : Nat} {rows : List Nat}
    (coverage : ∃ p ∈ old.rows, E19Unordered.Equivalent 12 rows p)
    (transition : Transition old next) (legal : E19CensusInduction.Legal (m :: rows))
    (nd : rows.Nodup) : ∃ p ∈ next.rows, E19Unordered.Equivalent 12 (m :: rows) p := by
  obtain ⟨p,hp,iso⟩ := coverage
  obtain ⟨edges,regularity,pass⟩ := transition p hp
  cases legal with
  | extend previous bound linear lower upper budget =>
    exact E19CensusAdvance.advance iso nd previous.bounds regularity pass bound linear lower upper budget

end E19IndexedCensus
#print axioms E19IndexedCensus.Bank.address_mem
#print axioms E19IndexedCensus.valid_of_address
#print axioms E19IndexedCensus.checked_of_addresses
#print axioms E19IndexedCensus.leaf_entry
#print axioms E19IndexedCensus.branch_entries
#print axioms E19IndexedCensus.extend_family
