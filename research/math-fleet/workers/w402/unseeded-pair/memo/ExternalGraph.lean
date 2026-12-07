import ExternalPacking
import BallWitness
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace W402.ExternalGraph
open SimpleGraph

def outside {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (named : Finset V) (x : V) : Finset V := G.neighborFinset x \ named

theorem needed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (named choices : Finset V) (x : V) (quota : Nat) (floor : quota ≤ G.degree x)
    (covers : G.neighborFinset x ∩ named ⊆ choices) :
    quota - choices.card ≤ (outside G named x).card := by
  have split := Finset.card_sdiff_add_card_inter (G.neighborFinset x) named
  rw [G.card_neighborFinset_eq_degree] at split
  have upper := Finset.card_le_card covers
  change quota - choices.card ≤ (G.neighborFinset x \ named).card
  omega

theorem overlap_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (named : Finset V) {x y : V} (diff : x ≠ y) (squareFree : ¬ cycleGraph 4 ⊑ G) :
    (outside G named x ∩ outside G named y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨ux,uy⟩ := Finset.mem_inter.mp hu
  obtain ⟨vx,vy⟩ := Finset.mem_inter.mp hv
  have edge (i j : V) (member : j ∈ outside G named i) : G.Adj i j :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp member).1
  apply Classical.byContradiction
  exact fun different => squareFree (BallWitness.square_of_four (edge _ _ ux) (edge _ _ uy).symm
    (edge _ _ vy) (edge _ _ vx).symm diff different)

theorem path_excludes_overlap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (named : Finset V) (x : V) (xs : List V)
    (positive : 3 ≤ (x :: xs).length + 1)
    (forbidden : ¬ cycleGraph ((x :: xs).length + 1) ⊑ G)
    (distinct : (x :: xs).Nodup) (path : (x :: xs).IsChain G.Adj)
    (known : ∀ v ∈ x :: xs, v ∈ named) :
    Disjoint (outside G named x) (outside G named ((x :: xs).getLast (by simp))) := by
  apply Finset.disjoint_left.mpr
  intro w left right
  have leading := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp left).1
  have closing := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp right).1
  have outsideNamed := (Finset.mem_sdiff.mp left).2
  have unused : w ∉ x :: xs := fun member => outsideNamed (known w member)
  have cycle := BallWitness.cycle_of_ring G (w :: x :: xs) positive
    (List.nodup_cons.mpr ⟨unused,distinct⟩) (List.isChain_cons_cons.mpr ⟨leading.symm,path⟩)
    (fun _ => closing)
  exact forbidden cycle

end W402.ExternalGraph
#print axioms W402.ExternalGraph.needed
#print axioms W402.ExternalGraph.overlap_one
#print axioms W402.ExternalGraph.path_excludes_overlap
