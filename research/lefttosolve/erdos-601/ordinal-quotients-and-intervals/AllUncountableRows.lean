import UncountableReservoirs
import RowInteraction

/-! # Independent sets across uncountable rows -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- An aleph-one union of sets of size at most aleph one has size at most aleph one. -/
theorem mk_iUnion_le_aleph_one {I X : Type} (bound : #I ≤ ℵ₁) (S : I → Set X)
    (pieces : ∀ i, #(S i) ≤ ℵ₁) : #(⋃ i, S i) ≤ ℵ₁ := by
  have upper : (⨆ i, #(S i)) ≤ ℵ₁ := ciSup_le' pieces
  exact (Cardinal.mk_iUnion_le S).trans (calc
    #I * (⨆ i, #(S i)) ≤ ℵ₁ * ℵ₁ := by gcongr
    _ = ℵ₁ := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1))

/-- A graph with neighborhoods of size at most aleph one has connected
components of size at most aleph one, irrespective of the total vertex set. -/
theorem component_mk_le_aleph_one {I : Type} (Q : SimpleGraph I)
    (degree : ∀ i, #(Q.neighborSet i) ≤ ℵ₁) (C : Q.ConnectedComponent) : #C.supp ≤ ℵ₁ := by
  classical
  refine C.ind (fun root => ?_)
  let level : ℕ → Set I := Nat.rec {root} (fun _ X => ⋃ j : X, Q.neighborSet j.val)
  have size (n : ℕ) : #(↥(level n)) ≤ ℵ₁ := by
    induction n with
    | zero =>
      change #({root} : Set I) ≤ ℵ₁
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.le.trans (Cardinal.aleph0_le_aleph 1)
    | succ n ih => exact mk_iUnion_le_aleph_one ih _ (fun j => degree j.val)
  have all : #(⋃ n, level n) ≤ ℵ₁ := mk_iUnion_le_aleph_one
    (by simpa only [Cardinal.mk_nat] using Cardinal.aleph0_le_aleph (1 : Ordinal.{0})) level size
  apply le_trans (Cardinal.mk_le_mk_of_subset _) all
  intro i hi
  have reach : Q.Reachable root i :=
    (SimpleGraph.ConnectedComponent.exact (((Q.connectedComponentMk root).mem_supp_iff i).mp hi)).symm
  have rel := (Q.reachable_iff_reflTransGen _ _).mp reach
  apply Set.mem_iUnion.mpr
  clear hi reach
  induction rel with
  | refl => exact ⟨0, Set.mem_singleton _⟩
  | tail _ edge ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Set.mem_iUnion.mpr ⟨⟨_,hn⟩,edge⟩⟩

/-- In a locally countable graph each aleph-one-sized row interacts with
at most aleph-one other rows. -/
theorem interaction_degree_le_aleph_one {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (width : #V ≤ ℵ₁) (degree : ∀ x, (G.neighborSet x).Countable) (i : I) :
    #((rowInteraction G).neighborSet i) ≤ ℵ₁ := by
  let parts (v : V) := (fun z : I ×ₗ V => (ofLex z).1) '' G.neighborSet (toLex (i,v))
  have cover : (rowInteraction G).neighborSet i ⊆ ⋃ v, parts v := by
    rintro j ⟨_, v, w, adj⟩
    exact Set.mem_iUnion.mpr ⟨v, toLex (j,w), adj, rfl⟩
  have each (v : V) : #(parts v) ≤ ℵ₁ :=
    ((degree (toLex (i,v))).image _).le_aleph0.trans (Cardinal.aleph0_le_aleph 1)
  exact (Cardinal.mk_le_mk_of_subset cover).trans (mk_iUnion_le_aleph_one width parts each)

/-- With arbitrarily many rows of cardinality aleph one, one independent
set in a locally countable graph meets *every* row uncountably often. -/
theorem simultaneous_all_uncountable_rows {I V : Type} (width : #V = ℵ₁)
    (G : SimpleGraph (I ×ₗ V)) (degree : ∀ x, (G.neighborSet x).Countable) :
    ∃ S : Set (I ×ₗ V), G.IsIndepSet S ∧
      ∀ i : I, ℵ₁ ≤ #({v : V | toLex (i,v) ∈ S} : Set V) := by
  classical
  let Q := rowInteraction G
  let B (i : I) := Set.range (fun v : V => toLex (i,v))
  have large (i : I) : ¬ (B i).Countable := by
    intro ct
    have inject : Function.Injective (fun v : V => toLex (i,v)) :=
      fun _ _ eq => congrArg (fun z : I ×ₗ V => (ofLex z).2) eq
    have full : #(B i) = ℵ₁ := by
      exact (Cardinal.mk_range_eq _ inject).trans width
    exact Cardinal.aleph0_lt_aleph_one.not_ge (full ▸ ct.le_aleph0)
  have localSets (c : Q.ConnectedComponent) :
      ∃ S : Set (I ×ₗ V), G.IsIndepSet S ∧ ∀ i ∈ c.supp, ℵ₁ ≤ #(S ∩ B i : Set _) := by
    let _ : Nonempty c.supp := c.nonempty_supp.to_subtype
    have size := component_mk_le_aleph_one Q (interaction_degree_le_aleph_one G width.le degree) c
    obtain ⟨S, free, visits⟩ := simultaneous_uncountable_reservoirs size G degree
      (fun i : c.supp => B i.val) (fun i => large i.val)
    exact ⟨S, free, fun i hi => visits ⟨i,hi⟩⟩
  choose part free visits using localSets
  let S : Set (I ×ₗ V) := {x | x ∈ part (Q.connectedComponentMk (ofLex x).1)}
  refine ⟨S, (isIndepSet_iff G).mpr ?_, ?_⟩
  · rintro ⟨i,v⟩ hi ⟨j,w⟩ hj ne adj
    have eq : Q.connectedComponentMk i = Q.connectedComponentMk j := by
      by_cases same : i = j
      · exact congrArg Q.connectedComponentMk same
      · exact SimpleGraph.ConnectedComponent.sound ((show Q.Adj i j from ⟨same,v,w,adj⟩).reachable)
    change toLex (i,v) ∈ part (Q.connectedComponentMk i) at hi
    change toLex (j,w) ∈ part (Q.connectedComponentMk j) at hj
    rw [← eq] at hj
    exact (free _ hi hj ne) adj
  · intro i
    let c := Q.connectedComponentMk i
    let A := ({x : V | toLex (i,x) ∈ S} : Set V)
    have cover : part c ∩ B i ⊆ (fun x : V => toLex (i,x)) '' A := by
      rintro _ ⟨inside, v, rfl⟩
      exact ⟨v, inside, rfl⟩
    exact (visits c i (show i ∈ c.supp from rfl)).trans
      ((Cardinal.mk_le_mk_of_subset cover).trans Cardinal.mk_image_le)

end OrdinalRay

#print axioms OrdinalRay.mk_iUnion_le_aleph_one
#print axioms OrdinalRay.component_mk_le_aleph_one
#print axioms OrdinalRay.interaction_degree_le_aleph_one
#print axioms OrdinalRay.simultaneous_all_uncountable_rows
