import CardinalReservoirs
import RowInteraction

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- A union of at most κ sets of size at most κ has size at most κ. -/
theorem mk_iUnion_le_infinite_cardinal {I X : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (bound : #I ≤ κ) (S : I → Set X)
    (pieces : ∀ i, #(S i) ≤ κ) : #(⋃ i, S i) ≤ κ := by
  have upper : (⨆ i, #(S i)) ≤ κ := ciSup_le' pieces
  exact (Cardinal.mk_iUnion_le S).trans (calc
    #I * (⨆ i, #(S i)) ≤ κ * κ := by gcongr
    _ = κ := Cardinal.mul_eq_self infinite)

/-- A graph with neighborhoods of size at most κ has connected
components of size at most κ, irrespective of the total vertex set. -/
theorem component_mk_le_infinite_cardinal {I : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (Q : SimpleGraph I)
    (degree : ∀ i, #(Q.neighborSet i) ≤ κ) (C : Q.ConnectedComponent) : #C.supp ≤ κ := by
  classical
  refine C.ind (fun root => ?_)
  let level : ℕ → Set I := Nat.rec {root} (fun _ X => ⋃ j : X, Q.neighborSet j.val)
  have size (n : ℕ) : #(↥(level n)) ≤ κ := by
    induction n with
    | zero =>
      change #({root} : Set I) ≤ κ
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.le.trans infinite
    | succ n ih => exact mk_iUnion_le_infinite_cardinal infinite ih _ (fun j => degree j.val)
  have all : #(⋃ n, level n) ≤ κ := mk_iUnion_le_infinite_cardinal infinite
    (by simpa only [Cardinal.mk_nat] using infinite) level size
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

/-- When all degrees are at most κ, each row of size at most κ interacts with at most κ other rows. -/
theorem interaction_degree_le_infinite_cardinal {I V : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (G : SimpleGraph (I ×ₗ V))
    (width : #V ≤ κ) (degree : ∀ x, #(G.neighborSet x) ≤ κ) (i : I) :
    #((rowInteraction G).neighborSet i) ≤ κ := by
  let parts (v : V) := (fun z : I ×ₗ V => (ofLex z).1) '' G.neighborSet (toLex (i,v))
  have cover : (rowInteraction G).neighborSet i ⊆ ⋃ v, parts v := by
    rintro j ⟨_, v, w, adj⟩
    exact Set.mem_iUnion.mpr ⟨v, toLex (j,w), adj, rfl⟩
  have each (v : V) : #(parts v) ≤ κ :=
    Cardinal.mk_image_le.trans (degree (toLex (i,v)))
  exact (Cardinal.mk_le_mk_of_subset cover).trans (mk_iUnion_le_infinite_cardinal infinite width parts each)

/-- For arbitrarily many rows of size κ, preservation of small neighborhood unions gives
one independent set meeting every row in κ vertices. -/
theorem simultaneous_all_cardinal_rows {I V : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (width : #V = κ)
    (G : SimpleGraph (I ×ₗ V)) (closed : SmallNeighborhoodUnions κ G) :
    ∃ S : Set (I ×ₗ V), G.IsIndepSet S ∧
      ∀ i : I, κ ≤ #({v : V | toLex (i,v) ∈ S} : Set V) := by
  classical
  let Q := rowInteraction G
  let B (i : I) := Set.range (fun v : V => toLex (i,v))
  have large (i : I) : κ ≤ #(B i) := by
    have inject : Function.Injective (fun v : V => toLex (i,v)) :=
      fun _ _ eq => congrArg (fun z : I ×ₗ V => (ofLex z).2) eq
    have full : #(B i) = κ := by
      exact (Cardinal.mk_range_eq _ inject).trans width
    exact full.ge
  have localSets (c : Q.ConnectedComponent) :
      ∃ S : Set (I ×ₗ V), G.IsIndepSet S ∧ ∀ i ∈ c.supp, κ ≤ #(S ∩ B i : Set _) := by
    let _ : Nonempty c.supp := c.nonempty_supp.to_subtype
    have size := component_mk_le_infinite_cardinal infinite Q (interaction_degree_le_infinite_cardinal infinite G width.le
      (fun x => (smallNeighborhoodUnions_degree infinite G closed x).le)) c
    obtain ⟨S, free, visits⟩ := simultaneous_cardinal_reservoirs infinite size G closed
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

#print axioms OrdinalRay.mk_iUnion_le_infinite_cardinal
#print axioms OrdinalRay.component_mk_le_infinite_cardinal
#print axioms OrdinalRay.interaction_degree_le_infinite_cardinal
#print axioms OrdinalRay.simultaneous_all_cardinal_rows
