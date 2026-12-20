import E19IndexedCensus
import E19PaletteDecision

namespace E19SurvivorRouter
open E19IndexedCensus E19CensusInduction E19Unordered E19LayerWitness

def charge (size : Nat) : Nat := size * (size - 1) / 2 - 1

def cap (rows : List Nat) : Nat :=
  min (11 - rows.length) ((23 - loss rows) / charge (minimum rows))

def allowsCut (rows : List Nat) (k code : Nat) : Bool :=
  decide (0 < k ∧ k + cap rows ≤ 5 ∧ rows.Nodup) &&
    E19Packed.Fast.scan k (E19PaletteDecision.decode rows code) (fun _ => 0)

/-- Every original six-line representative has an arithmetic palette
certificate or a checked address in the smaller continuation catalogue. -/
def Routed (allRows active : Bank) : Prop :=
  ∀ p ∈ allRows.rows, (∃ k code, allowsCut p k code = true) ∨ p ∈ active.rows

theorem cutLeaf (model : List Nat) (active : Bank) (k code : Nat)
    (ok : allowsCut model k code = true) : Routed (.leaf model) active := by
  intro p hp
  have eq : p = model := List.mem_singleton.mp hp
  subst p
  exact Or.inl ⟨k,code,ok⟩

theorem keepLeaf (model : List Nat) (active : Bank) (index : Nat)
    (eq : active.atAddress index = model) : Routed (.leaf model) active := by
  intro p hp
  have name : p = model := List.mem_singleton.mp hp
  subst p
  exact Or.inr (eq ▸ active.address_mem index)

theorem routeBranch {l r active : Bank} (a : Routed l active) (b : Routed r active) :
    Routed (.branch l r) active := by
  intro p hp
  rcases List.mem_append.mp hp with left | right
  · exact a p left
  · exact b p right

def CutWitness (original : List Nat) (allRows : Bank) : Prop :=
  ∃ p ∈ allRows.rows, Equivalent 12 original p ∧ ∃ k code, allowsCut p k code = true

/-- Apply the entire certified next transition or return the precise old model
with its whole-subtree palette certificate. Neither representation is assumed to
respect the order in which the original rows were supplied. -/
theorem applyLayer {allRows active next : Bank} (route : Routed allRows active)
    (step : Transition active next) {m : Nat} {old : List Nat}
    (original : ∃ p ∈ allRows.rows, Equivalent 12 old p)
    (legal : Legal (m :: old)) (distinct : old.Nodup) :
    CutWitness old allRows ∨ ∃ q ∈ next.rows, Equivalent 12 (m :: old) q := by
  obtain ⟨p,hp,iso⟩ := original
  rcases route p hp with cert | member
  · exact Or.inl ⟨p,hp,iso,cert⟩
  · exact Or.inr (extend_family ⟨p,member,iso⟩ step legal distinct)

end E19SurvivorRouter
#print axioms E19SurvivorRouter.cutLeaf
#print axioms E19SurvivorRouter.keepLeaf
#print axioms E19SurvivorRouter.routeBranch
#print axioms E19SurvivorRouter.applyLayer
