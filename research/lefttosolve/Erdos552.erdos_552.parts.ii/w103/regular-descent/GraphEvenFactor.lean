import RegularDescent
import GraphGadgetMate
import GraphIncidence

/-! Spanning even-degree factors of finite even-regular simple graphs. -/
namespace Ramsey552.GraphEvenFactor
open SimpleGraph Ramsey552.GraphIncidence Ramsey552.FiniteRestore Ramsey552.GadgetCardinality

/-- A finite j-regular graph has a spanning k-regular subgraph whenever
j and k are even and k≤j. The graph can be disconnected or empty. -/
theorem descent {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (j k : Nat) (degreeEven : j%2=0) (demandEven : k%2=0) (le : k≤j)
    (regular : ∀ v,G.degree v=j) :
    ∃ F : SimpleGraph V, F ≤ G ∧ ∀ [DecidableRel F.Adj] (v : V), F.degree v=k := by
  classical
  let spare : V → Nat := fun _ => j-k
  let demand : V → Nat := fun _ => k
  let g := incidence G spare
  let vs := GraphTutte.enumeration V
  let ps := GraphTutte.enumeration (Port G)
  let qs := GraphTutte.enumeration (Dummy spare)
  have regularPorts (v : V) : pop g.atPort v ps.elems=j :=
    (port_population G spare ps v).trans (regular v)
  have degreeLaw (v : V) : spare v + demand v=G.degree v :=
    (Nat.sub_add_cancel le).trans (regular v).symm
  have populationLaw (v : V) : pop g.atDummy v qs.elems+demand v=pop g.atPort v ps.elems := by
    rw [dummy_population G spare,port_population G spare]
    exact degreeLaw v
  have allCuts := FactorCuts.tutteConditions g vs ps qs demand populationLaw
    (fun live => RegularDescent.cuts g live vs ps qs j k degreeEven demandEven le regularPorts)
  obtain ⟨mate⟩ := GraphGadgetMate.mate_of_bounds g (tokens ps qs) allCuts
  exact prescribedSubgraph G spare vs ps qs demand degreeLaw mate

#print axioms descent
end Ramsey552.GraphEvenFactor
