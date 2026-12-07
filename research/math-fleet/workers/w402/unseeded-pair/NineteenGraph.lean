import NineteenExample
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace W402.NineteenExample
open SimpleGraph

def graph : SimpleGraph (Fin 19) where
  Adj i j := j.val ∈ neighbors i.val
  symm := ⟨fun i j h => (degrees_and_symmetry.1 j i).mp h⟩
  loopless := ⟨fun i => degrees_and_symmetry.2.1 i⟩

instance : DecidableRel graph.Adj := fun i j => inferInstanceAs (Decidable (j.val ∈ neighbors i.val))

theorem graph_degrees : ∀ i : Fin 19,
    graph.degree i = if i.val < 2 then 2 else if i.val = 13 then 4 else 3 := by
  decide +kernel

def ringPoint (i : Fin 16) : Fin 19 :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 6
  | 3 => 7
  | 4 => 18
  | 5 => 16
  | 6 => 17
  | 7 => 11
  | 8 => 5
  | 9 => 1
  | 10 => 4
  | 11 => 10
  | 12 => 12
  | 13 => 13
  | 14 => 9
  | _ => 3

private theorem points_distinct : ∀ i j : Fin 16, ringPoint i = ringPoint j → i = j := by
  decide +kernel

private theorem next_edge : ∀ i : Fin 16, graph.Adj (ringPoint i) (ringPoint (i+1)) := by
  decide +kernel

theorem sixteen_cycle : cycleGraph 16 ⊑ graph := by
  refine ⟨⟨⟨ringPoint,?_⟩,fun {i j} h => points_distinct i j h⟩⟩
  intro i j edge
  rcases cycleGraph_adj.mp edge with h | h
  · have same : i = j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [same] using (next_edge j).symm
  · have same : j = i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [same] using next_edge i

theorem no_square : ¬ cycleGraph 4 ⊑ graph := by
  rintro ⟨copy⟩
  apply no_four_ring (fun i => (copy i).val) (fun i => (copy i).isLt)
  · intro i j same
    exact copy.injective' (Fin.ext same)
  · intro i
    apply copy.toHom.map_adj
    apply cycleGraph_adj.mpr
    exact Or.inr (by simp)

theorem no_octagon : ¬ cycleGraph 8 ⊑ graph := by
  rintro ⟨copy⟩
  apply no_eight_ring (fun i => (copy i).val) (fun i => (copy i).isLt)
  · intro i j same
    exact copy.injective' (Fin.ext same)
  · intro i
    apply copy.toHom.map_adj
    apply cycleGraph_adj.mpr
    exact Or.inr (by simp)

end W402.NineteenExample
#print axioms W402.NineteenExample.no_square
#print axioms W402.NineteenExample.no_octagon
#print axioms W402.NineteenExample.sixteen_cycle
#print axioms W402.NineteenExample.graph_degrees
