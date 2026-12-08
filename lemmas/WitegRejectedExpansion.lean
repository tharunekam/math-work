module
public import WitegRejectedChildren
@[expose] public section
namespace WitegRejectedDispatch
open WitegForest

/-- A node can be certified by closing its children. The dispatcher may also
    prune it earlier by either comparison, independently of the six lookahead slabs. -/
theorem expand_or_prune (c : Config) (s : State) (d L : Nat) (ps : List Pair)
    (hj : jumpOf s = L)
    (hcut : (if c.residue then decide (2*L > 4*c.Z - 1) else decide (L ≥ c.Z)) = false)
    (hp : candidates c L s.tags = ps)
    (hc : (WitegTreeTraversal.childrenCount (visit c d) (checkedNext s L ps)).unresolved = 0) :
    (visit c (d+1) s).unresolved = 0 := by
  cases hlo : s.ratio.lt target with
  | false => exact visit_lower c s d (lower_decision c s hlo)
  | true =>
    cases hhi : (Fraction.product [s.ratio,c.base,terminalCap c L,capacity c L s.tags]).lt target with
    | true => exact visit_upper c s d (upper_decision c s L _ _ hlo hj rfl rfl hhi)
    | false =>
      have actual := children_decision c s L _ _ ps hlo hj rfl rfl hhi hcut hp
      rw [next_checked] at actual
      exact visit_children c s d _ actual hc

/-- An upper certificate also closes the node if the lower comparison fires first. -/
theorem prune_either (c : Config) (s : State) (d L : Nat) (t a : Fraction)
    (hj : jumpOf s = L) (ht : terminalCap c L = t) (ha : capacity c L s.tags = a)
    (hu : (Fraction.product [s.ratio,c.base,t,a]).lt target = true) :
    (visit c (d+1) s).unresolved = 0 := by
  cases hlo : s.ratio.lt target with
  | false => exact visit_lower c s d (lower_decision c s hlo)
  | true => exact visit_upper c s d (upper_decision c s L t a hlo hj ht ha hu)

#print axioms expand_or_prune
#print axioms prune_either
end WitegRejectedDispatch
