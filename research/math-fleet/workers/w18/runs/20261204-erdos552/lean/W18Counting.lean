import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Local counting constraints for C₄-free graphs

These are standard two-path counts, recorded as reusable lemmas for the w18
research on Erdős 552(ii). They do not prove that open problem. The explicit
four-cycle embedding follows the elementary construction also used in canonical
`proofs/Erdos552.erdos_552.parts.ii.R1.H1.lean` at
`8658cf2cd8a14e95ca39ddbbc4ac10b882920ca7`.
-/

namespace W18Counting

open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V)

/-- Four distinct vertices forming the four indicated edges give a non-induced
copy of the four-cycle. Extra edges between these vertices are permitted. -/
theorem cycle_four_of_two_common {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : (cycleGraph 4).IsContained G := by
  let f : Fin 4 → V := ![a, x, b, y]
  have hinj : Function.Injective f := by
    intro i j hij
    have hax' := G.ne_of_adj hax
    have hbx' := G.ne_of_adj hbx
    have hay' := G.ne_of_adj hay
    have hby' := G.ne_of_adj hby
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
      | exact hax' hij | exact hax' hij.symm
      | exact hbx' hij | exact hbx' hij.symm
      | exact hay' hij | exact hay' hij.symm
      | exact hby' hij | exact hby' hij.symm
      | exact hab hij | exact hab hij.symm | exact hxy hij | exact hxy hij.symm
  have hmap : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simpa [f] using hax
      | simpa [f] using hax.symm
      | simpa [f] using hbx
      | simpa [f] using hbx.symm
      | simpa [f] using hay
      | simpa [f] using hay.symm
      | simpa [f] using hby
      | simpa [f] using hby.symm
  exact ⟨⟨⟨f, fun {i j} hij => hmap i j hij⟩, hinj⟩⟩

/-- In a C₄-free graph a pair of distinct vertices has at most one common neighbor. -/
theorem common_neighbor_unique (hC4 : ¬ (cycleGraph 4).IsContained G)
    {a b x y : V} (hab : a ≠ b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  exact hC4 (cycle_four_of_two_common G hab hxy hax hbx hay hby)

/-- Set-valued version of the codegree-one constraint. -/
theorem commonNeighbors_subsingleton (hC4 : ¬ (cycleGraph 4).IsContained G)
    {a b : V} (hab : a ≠ b) : (G.commonNeighbors a b).Subsingleton := by
  intro x hx y hy
  exact common_neighbor_unique G hC4 hab hx.1 hx.2 hy.1 hy.2

variable [Fintype V] [DecidableRel G.Adj]

/-- The finite codegree of distinct vertices is at most one. -/
theorem card_commonNeighbors_le_one (hC4 : ¬ (cycleGraph 4).IsContained G)
    {a b : V} (hab : a ≠ b) : Fintype.card (G.commonNeighbors a b) ≤ 1 := by
  let : Subsingleton (G.commonNeighbors a b) :=
    ⟨fun x y => Subtype.ext (commonNeighbors_subsingleton G hC4 hab x.property y.property)⟩
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

variable [DecidableEq V]

/-- The two-step neighborhoods based at distinct neighbors of a fixed vertex,
with the original vertex deleted, are pairwise disjoint. -/
theorem deleted_neighbor_sets_disjoint (hC4 : ¬ (cycleGraph 4).IsContained G)
    (v : V) :
    (G.neighborFinset v : Set V).PairwiseDisjoint
      (fun u => (G.neighborFinset u).erase v) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hax hbx
  have hax' := (Finset.mem_erase.mp hax).2
  have hbx' := (Finset.mem_erase.mp hbx).2
  have heq : v = x := common_neighbor_unique G hC4 hab
    ((G.mem_neighborFinset v a).mp ha).symm ((G.mem_neighborFinset v b).mp hb).symm
    ((G.mem_neighborFinset a x).mp hax') ((G.mem_neighborFinset b x).mp hbx')
  exact (Finset.mem_erase.mp hax).1 heq.symm

/-- At most `N-1` distinct nonreturning walks of length two start at a fixed
vertex in a C₄-free graph. This is the local degree-capacity inequality. -/
theorem neighbor_degree_capacity (hC4 : ¬ (cycleGraph 4).IsContained G) (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ Fintype.card V - 1 := by
  have hcard :
      ((G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)).card =
        ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    rw [Finset.card_biUnion (deleted_neighbor_sets_disjoint G hC4 v)]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr
      ((G.mem_neighborFinset v u).mp hu).symm), G.card_neighborFinset_eq_degree]
  rw [← hcard]
  calc
    _ ≤ (Finset.univ.erase v).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxu).1, Finset.mem_univ x⟩
    _ = Fintype.card V - 1 := by simp

/-- A minimum-degree lower bound leaves an explicit local budget for the
degrees above that lower bound. -/
theorem neighbor_degree_excess_capacity (hC4 : ¬ (cycleGraph 4).IsContained G)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ u, d ≤ G.degree u) (v : V) :
    G.degree v * (d - 1) +
      (∑ u ∈ G.neighborFinset v, (G.degree u - d)) ≤ Fintype.card V - 1 := by
  calc
    _ = ∑ u ∈ G.neighborFinset v, ((d - 1) + (G.degree u - d)) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
      apply Finset.sum_congr rfl
      intro u hu
      have := hdeg u
      omega
    _ ≤ Fintype.card V - 1 := neighbor_degree_capacity G hC4 v

/-- The degree-weighted global form of the two-path capacity bound. -/
theorem sum_degree_pred_le (hC4 : ¬ (cycleGraph 4).IsContained G) :
    ∑ v, G.degree v * (G.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hswap :
      (∑ v, ∑ u ∈ G.neighborFinset v, (G.degree u - 1)) =
        ∑ u, G.degree u * (G.degree u - 1) := by
    simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    simp_rw [G.adj_comm]
    rw [← Finset.sum_filter]
    simp [← G.neighborFinset_eq_filter]
  rw [← hswap]
  calc
    _ ≤ ∑ _v : V, (Fintype.card V - 1) :=
      Finset.sum_le_sum (fun v _ => neighbor_degree_capacity G hC4 v)
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

/-- A nonempty C₄-free graph of minimum degree at least `d` has at least
`d(d-1)+1` vertices. -/
theorem min_degree_moore_bound [Nonempty V]
    (hC4 : ¬ (cycleGraph 4).IsContained G) (d : ℕ)
    (hdeg : ∀ v, d ≤ G.degree v) : d * (d - 1) + 1 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hmul : G.degree v * (d - 1) ≤
      ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    calc
      _ = ∑ _u ∈ G.neighborFinset v, (d - 1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun u _ => Nat.sub_le_sub_right (hdeg u) 1)
  have h := (Nat.mul_le_mul_right (d - 1) (hdeg v)).trans
    (hmul.trans (neighbor_degree_capacity G hC4 v))
  have hn : 0 < Fintype.card V := Fintype.card_pos
  omega

end W18Counting

#print axioms W18Counting.cycle_four_of_two_common
#print axioms W18Counting.common_neighbor_unique
#print axioms W18Counting.commonNeighbors_subsingleton
#print axioms W18Counting.card_commonNeighbors_le_one
#print axioms W18Counting.deleted_neighbor_sets_disjoint
#print axioms W18Counting.neighbor_degree_capacity
#print axioms W18Counting.neighbor_degree_excess_capacity
#print axioms W18Counting.sum_degree_pred_le
#print axioms W18Counting.min_degree_moore_bound
