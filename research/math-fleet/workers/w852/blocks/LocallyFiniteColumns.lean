import IndependentSchedule
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Pairing

/-! Independent sets preserving columns in locally finite graphs. -/

namespace OrdinalRay

universe u v

open SimpleGraph

/-- One independent set meets every member of a countable family infinitely often. -/
theorem simultaneous_countable_thinning {V : Type u} {J : Type v} [Countable J] [Nonempty J]
    (G : SimpleGraph V) (B : J → Set V) (large : ∀ j, (B j).Infinite)
    (hfin : ∀ x, (G.neighborSet x).Finite) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ j, (S ∩ B j).Infinite := by
  classical
  obtain ⟨enum, onto⟩ := exists_surjective_nat J
  let slot (n : ℕ) := enum (Nat.unpair n).1
  obtain ⟨f, hf, hi, ha⟩ := independent_schedule G (fun n => B (slot n))
    (fun n => large (slot n)) hfin
  refine ⟨Set.range f, (isIndepSet_iff G).2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
    rcases lt_trichotomy i j with h | h | h
    · exact ha i j h
    · exact (ne (congrArg f h)).elim
    · exact fun e => ha j i h e.symm
  · intro j
    obtain ⟨a, ea⟩ := onto j
    let g (n : ℕ) := f (Nat.pair a n)
    have ig : Function.Injective g := fun m n e => (Nat.pair_eq_pair.mp (hi e)).2
    apply (Set.infinite_range_of_injective ig).mono
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨Nat.pair a n, rfl⟩, ?_⟩
    simpa [g, slot, Nat.unpair_pair, ea] using hf (Nat.pair a n)

/-- A countably branching simple graph has countable connected components. -/
theorem component_countable {V : Type u} (G : SimpleGraph V)
    (hct : ∀ v, (G.neighborSet v).Countable) (C : G.ConnectedComponent) :
    C.supp.Countable := by
  classical
  refine C.ind (fun root => ?_)
  let level : ℕ → Set V := Nat.rec {root} (fun _ X => ⋃ x ∈ X, G.neighborSet x)
  have hlevel (n : ℕ) : (level n).Countable := by
    induction n with
    | zero => exact Set.countable_singleton _
    | succ n ih => exact ih.biUnion (fun x _ => hct x)
  apply (Set.countable_iUnion hlevel).mono
  intro v hv
  have reach : G.Reachable root v :=
    (SimpleGraph.ConnectedComponent.exact (((G.connectedComponentMk root).mem_supp_iff v).mp hv)).symm
  have rel := (G.reachable_iff_reflTransGen _ _).mp reach
  apply Set.mem_iUnion.mpr
  clear hv reach
  induction rel with
  | refl => exact ⟨0, Set.mem_singleton _⟩
  | tail _ edge ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hn, edge⟩⟩⟩

/-- The block graph joins distinct columns that are connected by one original edge. -/
def blockGraph {J : Type u} (G : SimpleGraph (J × ℕ)) : SimpleGraph J where
  Adj i j := i ≠ j ∧ ∃ n m : ℕ, G.Adj (i,n) (j,m)
  symm := ⟨fun _ _ ⟨ne,n,m,h⟩ => ⟨ne.symm,m,n,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem block_neighbors_countable {J : Type u} (G : SimpleGraph (J × ℕ))
    (hfin : ∀ x, (G.neighborSet x).Finite) (i : J) :
    ((blockGraph G).neighborSet i).Countable := by
  have count := Set.countable_iUnion (fun n : ℕ => ((hfin (i,n)).countable.image Prod.fst))
  apply count.mono
  rintro j ⟨_,n,m,adj⟩
  exact Set.mem_iUnion.mpr ⟨n, ⟨(j,m),adj,rfl⟩⟩

/-- Simultaneous independent thinning over an arbitrary number of disjoint countable
columns. Each column retains infinitely many vertices in the same independent set. -/
theorem simultaneous_all_columns {J : Type u} (G : SimpleGraph (J × ℕ))
    (hfin : ∀ x, (G.neighborSet x).Finite) :
    ∃ S : Set (J × ℕ), G.IsIndepSet S ∧ ∀ i : J, {n : ℕ | (i,n) ∈ S}.Infinite := by
  classical
  let Q := blockGraph G
  let B (i : J) : Set (J × ℕ) := Set.range (fun n : ℕ => (i,n))
  have hB (i : J) : (B i).Infinite := Set.infinite_range_of_injective
    (fun _ _ e => congrArg Prod.snd e)
  have localSets (c : Q.ConnectedComponent) :
      ∃ S : Set (J × ℕ), G.IsIndepSet S ∧ ∀ i ∈ c.supp, (S ∩ B i).Infinite := by
    let : Countable c.supp := component_countable Q (block_neighbors_countable G hfin) c
    let : Nonempty c.supp := c.nonempty_supp.to_subtype
    obtain ⟨S, hi, hall⟩ := simultaneous_countable_thinning G
      (fun i : c.supp => B i.val) (fun i => hB i.val) hfin
    exact ⟨S,hi,fun i h => hall ⟨i,h⟩⟩
  choose localSet indep visits using localSets
  let S : Set (J × ℕ) := {x | x ∈ localSet (Q.connectedComponentMk x.1)}
  refine ⟨S, (isIndepSet_iff G).2 ?_, ?_⟩
  · rintro ⟨i,n⟩ hi ⟨j,m⟩ hj ne adj
    have eq : Q.connectedComponentMk i = Q.connectedComponentMk j := by
      by_cases e : i = j
      · exact congrArg Q.connectedComponentMk e
      · exact SimpleGraph.ConnectedComponent.sound
          ((show Q.Adj i j from ⟨e,n,m,adj⟩).reachable)
    change (i,n) ∈ localSet (Q.connectedComponentMk i) at hi
    change (j,m) ∈ localSet (Q.connectedComponentMk j) at hj
    rw [← eq] at hj
    exact indep _ hi hj ne adj
  · intro i
    let c := Q.connectedComponentMk i
    have hits := visits c i (show i ∈ c.supp from rfl)
    by_contra finiteVisits
    have hf : {n : ℕ | (i,n) ∈ S}.Finite := by simpa using finiteVisits
    apply hits
    apply (hf.image (fun n : ℕ => (i,n))).subset
    rintro _ ⟨hx, n, rfl⟩
    exact ⟨n, hx, rfl⟩

end OrdinalRay

#print axioms OrdinalRay.simultaneous_countable_thinning
#print axioms OrdinalRay.component_countable
#print axioms OrdinalRay.block_neighbors_countable
#print axioms OrdinalRay.simultaneous_all_columns
