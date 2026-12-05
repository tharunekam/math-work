import OriginalGraphFactor
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib

/-! Ordered original edges and local Fin slots realize the half-edge proof
on the actual Mathlib simple graph. -/
namespace Ramsey552.GraphIncidence
open Ramsey552.FiniteRestore Ramsey552.RestoreCases Ramsey552.MateProjection Ramsey552.OriginalGraphFactor
open Ramsey552.GadgetCardinality Ramsey552.CanonicalCount Ramsey552.CountIsomorphism
open SimpleGraph

variable {V : Type} (G : SimpleGraph V) (spare : V → Nat)

abbrev Port := {p : V × V // G.Adj p.1 p.2}
abbrev Dummy (spare : V → Nat) := (v : V) × Fin (spare v)

def incidence : Gadget V (Port G) (Dummy spare) where
  atPort := fun p => p.val.1
  atDummy := Sigma.fst
  opposite := fun p => ⟨(p.val.2,p.val.1),p.property.symm⟩
  involution := fun p => Subtype.ext (Prod.ext rfl rfl)
  external := fun p => p.property.ne'

def represents : Represents (incidence G spare) G.Adj where
  actual := fun p => p.property
  unique := fun _ _ e₁ e₂ => Subtype.ext (Prod.ext e₁ e₂)

/-- Complete finite lists have their ordinary Mathlib cardinality. -/
theorem enumeration_card {A : Type} [Fintype A] (xs : Enumeration A) :
    xs.elems.length = Fintype.card A := by
  classical
  let known : Enumeration A :=
    ⟨(Finset.univ : Finset A).toList,Finset.nodup_toList _,fun a => by simp⟩
  exact (lengthInvariant xs known).trans (by simp [known])

/-- Relational counting in the finite proof agrees with Mathlib cardinality
for arbitrary complete enumerations. -/
theorem count_subtype {A : Type} [Finite A] (xs : Enumeration A) (p : A → Prop) :
    num xs.elems p = Nat.card {x // p x} := by
  classical
  letI := Fintype.ofFinite {x // p x}
  let part := subtypeEnum xs p
  calc
    _ = part.elems.length := (selectLength xs.elems p).symm
    _ = Fintype.card {x // p x} := enumeration_card part
    _ = _ := Nat.card_eq_fintype_card.symm

theorem count_neighbors [Fintype V] [DecidableRel G.Adj] (xs : Enumeration V) (v : V) :
    num xs.elems (G.Adj v)=G.degree v := by
  classical
  rw [count_subtype]
  change Nat.card (G.neighborSet v)=G.degree v
  rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]

def portFibre (v : V) : {p : Port G // p.val.1=v} ≃ G.neighborSet v where
  toFun p := ⟨p.val.val.2,by
    change G.Adj v p.val.val.2
    exact Eq.mp (congrArg (fun w => G.Adj w p.val.val.2) p.property) p.val.property⟩
  invFun x := ⟨⟨⟨v,x.val⟩,x.property⟩,rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl
  right_inv _ := rfl

def dummyFibre (v : V) : {q : Dummy spare // q.val.1=v} ≃ Fin (spare v) where
  toFun q := cast (congrArg (fun w=>Fin (spare w)) q.property) q.val.2
  invFun k := ⟨⟨v,k⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨v',k⟩,h⟩
    change v'=v at h
    cases h
    rfl
  right_inv _ := rfl

theorem port_population [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ps : Enumeration (Port G)) (v : V) :
    pop (incidence G spare).atPort v ps.elems=G.degree v := by
  classical
  rw [popNum,count_subtype]
  exact (Nat.card_congr (portFibre G v)).trans
    (Nat.card_eq_fintype_card.trans (G.card_neighborSet_eq_degree v))

theorem dummy_population [Fintype V] [DecidableEq V]
    (qs : Enumeration (Dummy spare)) (v : V) :
    pop (incidence G spare).atDummy v qs.elems=spare v := by
  classical
  rw [popNum,count_subtype]
  exact (Nat.card_congr (dummyFibre spare v)).trans (Nat.card_fin _)

def originalFactorGraph {ps : Enumeration (Port G)} {f : V → Nat}
    (F : OriginalFactor (incidence G spare) ps f) : SimpleGraph V where
  Adj := factorEdge (incidence G spare) F
  symm := ⟨factorSymmetric (incidence G spare) F⟩
  loopless := ⟨factorLoopless (incidence G spare) F⟩

/-- The selected original incidences give a spanning Mathlib graph below
the original graph, with the specified Mathlib degree at every vertex. -/
theorem prescribedSubgraph [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (vs : Enumeration V) (ps : Enumeration (Port G)) (qs : Enumeration (Dummy spare))
    (f : V → Nat) (degreeLaw : ∀ v, spare v+f v=G.degree v)
    (mate : PerfectMate (incidence G spare)) :
    ∃ F : SimpleGraph V, F ≤ G ∧ ∀ [DecidableRel F.Adj] (v : V), F.degree v=f v := by
  classical
  let g := incidence G spare
  have law (v : V) : pop g.atDummy v qs.elems+f v=pop g.atPort v ps.elems := by
    rw [dummy_population G spare,port_population G spare]; exact degreeLaw v
  let selected := fromPerfectMate g mate ps qs f law
  let F := originalFactorGraph G spare selected
  refine ⟨F,?_,?_⟩
  · intro x y h
    exact factorSubgraph g (represents G spare) selected x y h
  · intro _ v
    have degree := graphDegree g (represents G spare) vs ps selected v
    exact (count_neighbors F vs v).symm.trans degree

end Ramsey552.GraphIncidence

#print axioms Ramsey552.GraphIncidence.port_population
#print axioms Ramsey552.GraphIncidence.dummy_population
#print axioms Ramsey552.GraphIncidence.prescribedSubgraph
