import BallNames
import BallModel
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.List.Chain

/-! A cycle in the padded table lifts to a cycle of exactly the same length
in the original graph. Every label on a cycle has an actual outgoing edge. -/
namespace W402.BallLift
open SimpleGraph W402.BallNames W402.BallModel

theorem ring_sources (vs : List Nat) : (ringEdges vs).map Prod.fst = vs := by
  cases vs with
  | nil => rfl
  | cons x xs =>
    apply List.map_fst_zip
    simp

theorem zipped_chain {A : Type*} (relation : A → A → Prop) (first a : A) (tail : List A)
    (edges : ∀ p ∈ (a :: tail).zip (tail ++ [first]), relation p.1 p.2) :
    (a :: tail).IsChain relation ∧ relation ((a :: tail).getLast (by simp)) first := by
  induction tail generalizing a with
  | nil => exact ⟨by simp, edges (a,first) List.mem_cons_self⟩
  | cons b rest ih =>
    have headEdge := edges (a,b) List.mem_cons_self
    obtain ⟨chain,closes⟩ := ih b (fun p member => edges p (List.mem_cons_of_mem (a,b) member))
    exact ⟨List.isChain_cons_cons.mpr ⟨headEdge,chain⟩,closes⟩

theorem lift_ring {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (names : List V) (distinctNames : names.Nodup) (fallback : V) (vs : List Nat)
    (length : 3 ≤ vs.length) (distinct : vs.Nodup)
    (edges : ∀ p ∈ ringEdges vs, indexed G names p.1 p.2 = true)
    (cycle_intro : ∀ l : List V, 3 ≤ l.length → l.Nodup → l.IsChain G.Adj →
      (∀ ne : l ≠ [], G.Adj (l.getLast ne) (l.head ne)) → cycleGraph l.length ⊑ G) :
    cycleGraph vs.length ⊑ G := by
  let label := fun i : Nat => names[i]?.getD fallback
  have bounded (i : Nat) (member : i ∈ vs) : i < names.length := by
    rw [← ring_sources vs] at member
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp member
    exact equal ▸ (indexed_bounds G (edges p hp)).1
  have mapped : (vs.map label).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro i j insideI insideJ different equal
    have hi := bounded i insideI
    have hj := bounded j insideJ
    have same : names.get ⟨i,hi⟩ = names.get ⟨j,hj⟩ := by
      simpa only [label,getElem?_pos names i hi,getElem?_pos names j hj,Option.getD_some,
        List.get_eq_getElem] using equal
    exact different (congrArg Fin.val (distinctNames.injective_get same))
  have real (p : Nat × Nat) (hp : p ∈ ringEdges vs) : G.Adj (label p.1) (label p.2) :=
    indexed_real G fallback (edges p hp)
  cases vs with
  | nil => simp at length
  | cons a tail =>
    obtain ⟨chain,closes⟩ := zipped_chain (fun x y => G.Adj (label x) (label y)) a a tail real
    have result := cycle_intro ((a :: tail).map label) (by simpa using length) mapped
      ((List.isChain_map label).mpr chain) (fun h => by simpa using closes)
    simpa only [List.length_map] using result

end W402.BallLift
#print axioms W402.BallLift.ring_sources
#print axioms W402.BallLift.zipped_chain
#print axioms W402.BallLift.lift_ring
