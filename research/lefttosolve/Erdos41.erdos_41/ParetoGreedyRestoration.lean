module
prelude
public import ParetoExchange
public import FrontierGreedyGrowth

@[expose] public section
namespace Erdos41.ParetoGreedyRestoration
open SuffixPareto

/-- Before the final Pareto site, even a fresh point inserted deep inside
the surviving row cannot be admissible. -/
theorem no_earlier (base t : List Nat) (x y : Nat) (m : Minimal base (x::t))
    (above : ∀z∈base,z<y) (fresh : y∉t++base) (earlier : y<x) :
    ¬PrefixTransplant.B3 (fun a => a∈y::(t++base)) :=
  fun yes => Nat.not_le_of_gt earlier (ParetoExchange.head_least base t x y m above fresh yes)

/-- The usual least fresh insertion, allowing all positions, reconstructs
the final site from its entire predecessor set. -/
theorem head_eq_pick (t : List Nat) (x : Nat) (m : Minimal [0] (x::t)) :
    x=FrontierGreedyGrowth.pick (t++[0]) := by
  let r := t++[0]
  have hs : 0∈r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have prior := tail m.1
  have spec := FrontierGreedyGrowth.pick_spec hs prior.2
  have nz : FrontierGreedyGrowth.pick r≠0 := fun eq => spec.1.1 (eq.symm ▸ hs)
  have lower := ParetoExchange.head_least [0] t x (FrontierGreedyGrowth.pick r) m
      (by intro z hz; simp at hz; omega) spec.1.1 spec.1.2
  have desc : (x::r).Pairwise (· > ·) := m.1.1
  have fresh : x∉r := fun hx => Nat.lt_irrefl x ((List.pairwise_cons.mp desc).1 x hx)
  have upper := spec.2.2 x fresh m.1.2
  exact Nat.le_antisymm lower upper

/-- Suppose precisely two additional successive sites are needed. If a
smaller individually admissible site is compatible with the proposed
penultimate one, that proposal cannot occur on a minimal final row. -/
theorem penultimate (base t : List Nat) (x z y : Nat) (m : Minimal base (z::x::t))
    (above : ∀a∈base,a<y) (early : y<x) (fresh : y∉x::(t++base)) :
    ¬PrefixTransplant.B3 (fun a => a∈y::x::(t++base)) := by
  have ord : (z::x::(t++base)).Pairwise (· > ·) := m.1.1
  have zx := (List.pairwise_cons.mp ord).1 x List.mem_cons_self
  exact no_earlier base (x::t) z y m above fresh (Nat.lt_trans early zx)

end Erdos41.ParetoGreedyRestoration
#print axioms Erdos41.ParetoGreedyRestoration.head_eq_pick
#print axioms Erdos41.ParetoGreedyRestoration.penultimate
