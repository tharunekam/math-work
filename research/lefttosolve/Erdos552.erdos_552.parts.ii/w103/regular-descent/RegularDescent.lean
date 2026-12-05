import OddBoundary
import BoundaryTotals
import RegularCutTotal

/-! All normalized Tutte cuts for a constant even demand in an even regular graph. -/
namespace Ramsey552.RegularDescent
open Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.GadgetCardinality Ramsey552.CoreEmbedding Ramsey552.NormalizedClasses
open Ramsey552.NormalizedOdd Ramsey552.FactorCuts Ramsey552.CanonicalCount
open Ramsey552.ComponentBoundary Ramsey552.OddBoundary Ramsey552.BoundaryTotals

/-- The generalized factor criterion applies to every pair of even degrees k≤j. -/
theorem cuts {V P Q : Type} [DecidableEq V] (G : Gadget V P Q) (s : Tok P Q→Prop)
    (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q) (j k : Nat)
    (degreeEven : j%2=0) (demandEven : k%2=0) (le : k≤j) (regularPorts : ∀v,pop G.atPort v ps.elems=j) :
    qOdd G s vs ps qs (fun _=>k)+
      num ps.elems (fun p=>kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s)+
      weighted vs.elems (fun v=>kind G s v=.t) (fun _=>k) ≤
      weighted vs.elems (fun v=>kind G s v=.s) (fun _=>k)+num ps.elems (fun p=>kind G s (G.atPort p)=.t) := by
  classical
  let us := uEnum G s vs
  let js := canonicalLabels (BEdge G s) (baseSymm G s) us
  let weight := fun c => ((baseVertices G s us c).map (fun i=>k+((cloudLists G s ps qs).leaves i).length)).sum
  have even (v : V) : pop G.atPort v ps.elems%2=0 := by rw [regularPorts,degreeEven]
  have ht (c : BC G s) : weight c%2=incoming G s ps c .t%2 :=
    component_parity G s us ps qs (fun _=>k) (fun _=>demandEven) c
  have hs (c : BC G s) : weight c%2=incoming G s ps c .s%2 :=
    (ht c).trans (equal_parity G s vs ps c even).symm
  have sides := regularSideBounds G s vs ps js j regularPorts
  have result := RegularCutTotal.regularCutOfComponents js.elems weight
    (fun c=>incoming G s ps c .s) (fun c=>incoming G s ps c .t) le
    (fun c _=>hs c) (fun c _=>ht c) sides.1 sides.2
  rw [weightedConstant,weightedConstant,regularPopulation G s vs ps j regularPorts .t]
  exact result

#print axioms cuts
end Ramsey552.RegularDescent
