import NoTwoCycles
import CycleIndex
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.SetTheory.Cardinal.NatCard

/-! The zero-codegree relation as a Mathlib graph. At excess two, each of its
connected components admits a faithful cyclic chart of all of its vertices. -/
namespace Ramsey552.LeaveComponents
open SimpleGraph EdgePentagons RegularOrders LeaveMatrix CycleCharts

def graph {n : Nat} (G : Graph (Fin n)) : SimpleGraph (Fin n) where
  Adj := Leave G
  symm := ⟨fun i j h => (leave_sym G i j).mp h⟩
  loopless := ⟨fun _ hi => hi.1 rfl⟩

private theorem nonempty_row {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (excess : n+k=k*k+3) (x : Fin n) : ((graph G).neighborSet x).Nonempty := by
  obtain ⟨a,b,_,pair⟩ := LeaveDegree.exactly_two_of_excess G reg excess x
  exact ⟨a,(pair a).mpr (Or.inl rfl)⟩

theorem cycles {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (excess : n+k=k*k+3) : (graph G).IsCycles := by
  intro x _
  obtain ⟨a,b,different,pair⟩ := LeaveDegree.exactly_two_of_excess G reg excess x
  apply Set.ncard_eq_two.mpr
  refine ⟨a,b,different,?_⟩
  ext z
  change Leave G x z ↔ z∈({a,b} : Set (Fin n))
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using pair z

theorem component_walk {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (excess : n+k=k*k+3) (c : (graph G).ConnectedComponent) :
    ∃ (v : Fin n) (p : (graph G).Walk v v), p.IsCycle ∧ p.toSubgraph.verts=c.supp := by
  obtain ⟨v,hv⟩ := c.nonempty_supp
  obtain ⟨p,cycle,cover⟩ := (cycles G reg excess).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv
    (nonempty_row G reg excess v)
  exact ⟨v,p,cycle,cover⟩

private theorem pair_of_known {V : Type} {P : V→Prop} {a b : V} (ne : a≠b) (ha : P a) (hb : P b)
    (two : ∃ u v : V,u≠v ∧ ∀z,P z ↔ z=u ∨ z=v) (z : V) :
    P z ↔ z=a ∨ z=b := by
  obtain ⟨u,v,_,pair⟩ := two
  have one := (pair _).mp ha
  have another := (pair _).mp hb
  have at_z := pair z
  grind

/-- The chart for a component uses the actual walk returned by Mathlib. -/
theorem chart {n k h : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (excess : n+k=k*k+3) (e : (graph G).ConnectedComponent ≃ Fin h) (j : Fin h) :
    ∃ d, Nonempty (Chart G (fun x=>e ((graph G).connectedComponentMk x)) j d) := by
  let c := e.symm j
  obtain ⟨v,p,hp,support⟩ := component_walk G reg excess c
  let d := p.length
  have long : 3≤d := hp.three_le_length
  have pos : 0<d := by omega
  let f (i : Int) := p.getVert (CycleIndex.index d i)
  have faithful (i l : Int) : f i=f l ↔ (d:Int)∣i-l := by
    rw [←CycleIndex.same pos]
    constructor
    · intro eq
      have I := CycleIndex.bounds pos i
      have L := CycleIndex.bounds pos l
      exact hp.getVert_injOn' (show CycleIndex.index d i≤d-1 by omega)
        (show CycleIndex.index d l≤d-1 by omega) eq
    · exact congrArg p.getVert
  have nextEdge (i : Int) : Leave G (f i) (f (i+1)) := by
    have edge := p.adj_getVert_succ (CycleIndex.bounds pos i)
    change (graph G).Adj (p.getVert (CycleIndex.index d i)) (p.getVert (CycleIndex.index d (i+1)))
    rcases CycleIndex.next pos i with ⟨_,same⟩|⟨last,wrap⟩
    · rw [same];exact edge
    · rw [wrap]
      change CycleIndex.index d i+1=p.length at last
      rw [last,p.getVert_length] at edge
      simpa only [Walk.getVert_zero] using edge
  have distinct (i : Int) : f (i+1)≠f (i-1) := by
    intro collapse
    exact CycleIndex.apart long i ((CycleIndex.same pos _ _).mpr ((faithful _ _).mp collapse))
  refine ⟨d,⟨{cycle := { pos := pos, vertex := f, periodic := ?_, distinct := distinct,
                         neighbors := ?_ }, faithful := faithful, label := ?_, covers := ?_}⟩⟩
  · intro i; exact congrArg p.getVert (CycleIndex.shift pos i)
  · intro i z
    have prev := nextEdge (i-1)
    rw [show i-1+1=i by omega] at prev
    exact pair_of_known (distinct i) (nextEdge i) ((leave_sym G _ _).mp prev)
      (LeaveDegree.exactly_two_of_excess G reg excess (f i)) z
  · intro i
    have member : f i∈p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr (p.getVert_mem_support _)
    rw [support,c.mem_supp_iff] at member
    exact (congrArg e member).trans (e.apply_symm_apply j)
  · intro z labelled
    have belongs : z∈c.supp := (c.mem_supp_iff z).mpr (e.injective (by simpa [c] using labelled))
    rw [←support] at belongs
    obtain ⟨t,at_t,limit⟩ := Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp belongs)
    by_cases lt : t<d
    · refine ⟨⟨t,lt⟩,?_⟩
      change p.getVert (CycleIndex.index d (t:Int))=z
      rw [CycleIndex.exact lt];exact at_t
    · have end_t : t=p.length := by change t≤d at limit;omega
      refine ⟨⟨0,pos⟩,?_⟩
      change p.getVert (CycleIndex.index d (0:Nat))=z
      rw [CycleIndex.exact pos,Walk.getVert_zero]
      simpa only [end_t,Walk.getVert_length] using at_t

/-- At excess two, there cannot be exactly two connected components in the
actual zero-codegree graph. -/
theorem component_count_ne_two {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (excess : n+k=k*k+3) : Nat.card (graph G).ConnectedComponent≠2 := by
  intro card
  let e := Finite.equivFinOfCardEq card
  obtain ⟨a,⟨C⟩⟩ := chart G reg excess e 0
  obtain ⟨b,⟨D⟩⟩ := chart G reg excess e 1
  exact NoTwoCycles.impossible G reg (fun x=>e ((graph G).connectedComponentMk x)) C D

#print axioms cycles
#print axioms component_walk
#print axioms chart
#print axioms component_count_ne_two
end Ramsey552.LeaveComponents
