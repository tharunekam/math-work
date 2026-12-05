import GraphIncidence
import GraphTutte
import OddCutBounds

namespace Ramsey552.GraphOddCuts
open SimpleGraph Finset
open Ramsey552.FiniteRestore Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.CanonicalCount Ramsey552.CountInvariance Ramsey552.CountIsomorphism Ramsey552.CoreEmbedding
open Ramsey552.NormalizedClasses Ramsey552.FactorCuts Ramsey552.GraphIncidence

variable {V : Type} (G : SimpleGraph V) (spare : V → Nat)
variable (live : Tok (Port G) (Dummy spare) → Prop)

/-- An edge of the U crossing graph is exactly an original edge between
its two U-class vertices. -/
theorem base_adj (i j : U (incidence G spare) live) :
    BEdge (incidence G spare) live i j ↔ G.Adj i.val j.val := by
  constructor
  · rintro ⟨p,q,eq⟩
    change (incidence G spare).opposite p.val=q.val at eq
    have out : p.val.val.2=q.val.val.1 := congrArg (fun t : Port G => t.val.1) eq
    have pi : p.val.val.1=i.val := p.property
    have qj : q.val.val.1=j.val := q.property
    rw [←pi,←qj,←out]
    exact p.val.property
  · intro edge
    let p : Port G := ⟨(i.val,j.val),edge⟩
    let q : Port G := ⟨(j.val,i.val),edge.symm⟩
    exact ⟨⟨p,rfl⟩,⟨q,rfl⟩,rfl⟩

/-- A graph isomorphism from the U crossing graph into a supplied actual
Mathlib graph gives the corresponding bound by its number of components. -/
private theorem capacity {W : Type} [Finite W] (H : SimpleGraph W)
    (vs : Enumeration V) (ps : Enumeration (Port G)) (qs : Enumeration (Dummy spare))
    (f : V → Nat) (mapVertex : U (incidence G spare) live → W) (inj : Function.Injective mapVertex)
    (onto : Function.Surjective mapVertex)
    (edge : ∀ i j, BEdge (incidence G spare) live i j ↔ H.Adj (mapVertex i) (mapVertex j)) :
    qOdd (incidence G spare) live vs ps qs f ≤ Nat.card H.ConnectedComponent := by
  classical
  let g := incidence G spare
  let K := BC g live
  let labels := canonicalLabels (BEdge g live) (baseSymm g live) (uEnum g live vs)
  letI : Fintype K := Fintype.ofList labels.elems labels.covers
  have walk (i j : U g live) : RestoreComponent.Walk (BEdge g live) i j ↔ H.Reachable (mapVertex i) (mapVertex j) :=
    (mappedWalk mapVertex (fun _ _ h => inj h) onto edge i j).trans (GraphTutte.walk_iff H _ _)
  let image : K → H.ConnectedComponent :=
    Quotient.lift (fun i => H.connectedComponentMk (mapVertex i))
      (fun _ _ w => SimpleGraph.ConnectedComponent.sound ((walk _ _).mp w))
  have unique : Function.Injective image := by
    intro x y
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        intro e
        have h : H.connectedComponentMk (mapVertex a)=H.connectedComponentMk (mapVertex b) := e
        exact Quotient.sound (s:=pathSetoid (BEdge g live) (baseSymm g live))
          ((walk a b).mpr (SimpleGraph.ConnectedComponent.exact h))
  have size : labels.elems.length=Nat.card K :=
    (GraphIncidence.enumeration_card labels).trans Nat.card_eq_fintype_card.symm
  calc
    _ ≤ labels.elems.length := OddCutBounds.qBound g live vs ps qs f
    _ = Nat.card K := size
    _ ≤ _ := Nat.card_le_card_of_injective image unique

/-- For any Finsets realizing the S and T classes, q is bounded by the
number of components of the actual graph induced outside their union. -/
theorem q_bound [Fintype V] [DecidableEq V] (vs : Enumeration V)
    (ps : Enumeration (Port G)) (qs : Enumeration (Dummy spare)) (f : V → Nat) (S T : Finset V)
    (hS : ∀ v, v∈S ↔ kind (incidence G spare) live v=.s)
    (hT : ∀ v, v∈T ↔ kind (incidence G spare) live v=.t) :
    qOdd (incidence G spare) live vs ps qs f ≤
      Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent := by
  classical
  let g := incidence G spare
  let K : Set V := ↑((S ∪ T)ᶜ : Finset V)
  have keep (v : V) : v∈K ↔ kind g live v=.u := by
    change v∈((S ∪ T)ᶜ : Finset V) ↔ _
    simp only [Finset.mem_compl,Finset.mem_union,hS,hT]
    change ¬(kind g live v=.s ∨ kind g live v=.t) ↔ kind g live v=.u
    cases kind g live v <;> decide
  let move (i : U g live) : K := ⟨i.val,(keep i.val).mpr i.property⟩
  apply capacity G spare live (G.induce K) vs ps qs f move
  · intro x y eq
    exact Subtype.ext (congrArg (fun a : K => a.val) eq)
  · intro y
    exact ⟨⟨y.val,(keep y.val).mp y.property⟩,rfl⟩
  · intro i j
    exact base_adj G spare live i j

/-- Convert sums over an arbitrary verified vertex enumeration to the
ordinary finite-type Mathlib sum. -/
theorem enum_sum {A : Type} [Fintype A] (xs : Enumeration A) (f : A → Nat) :
    sumOn xs.elems f=∑ a, f a := by
  classical
  let known : Enumeration A :=
    ⟨(Finset.univ : Finset A).toList, Finset.nodup_toList _, fun a => by simp⟩
  rw [enumerationSum xs known f]
  have fold (as : List A) : sumOn as f=(as.map f).sum := by
    induction as with
    | nil => rfl
    | cons a as ih => simp [sumOn,ih]
  change sumOn (Finset.univ : Finset A).toList f=_
  rw [fold,← List.sum_toFinset f (Finset.nodup_toList _),Finset.toList_toFinset]

/-- At an empty cut there are no T pendants. At most one connected
component and even total demand force the odd-component count to vanish.
The statement covers the empty vertex type. -/
theorem q_empty [Fintype V] (vs : Enumeration V) (ps : Enumeration (Port G))
    (qs : Enumeration (Dummy spare)) (f : V → Nat)
    (all : ∀ v, kind (incidence G spare) live v=.u)
    (few : Nat.card G.ConnectedComponent ≤ 1) (even : (∑ v, f v)%2=0) :
    qOdd (incidence G spare) live vs ps qs f=0 := by
  classical
  let g := incidence G spare
  have cap := capacity G spare live G vs ps qs f (fun i => i.val)
    (fun _ _ eq => Subtype.ext eq) (fun v => ⟨⟨v,all v⟩,rfl⟩) (base_adj G spare live)
  have par := OddCutBounds.emptyParity g live vs ps qs f all
  rw [enum_sum,even] at par
  change qOdd g live vs ps qs f ≤ Nat.card G.ConnectedComponent at cap
  change qOdd g live vs ps qs f = 0
  omega

end Ramsey552.GraphOddCuts

#print axioms Ramsey552.GraphOddCuts.base_adj
#print axioms Ramsey552.GraphOddCuts.q_bound
#print axioms Ramsey552.GraphOddCuts.q_empty
