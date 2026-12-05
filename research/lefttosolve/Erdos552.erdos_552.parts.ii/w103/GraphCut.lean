import CutIncidence
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Cut incidences in a quadrilateral-free simple graph

The explicit cycle embedding and common-neighbor uniqueness proofs below
are from W18Counting at tharunekam/math-work commit
4e082ebdf451618f61372b3502da95a1234d7dc0. Its archived kernel run is
https://github.com/tharunekam/math-work/actions/runs/47293627676 .
They apply to a subgraph copy, permitting extra edges among the four vertices.
The filtered-codegree and finite cut results then use the actual Mathlib graph.
-/

namespace Ramsey552.GraphCut

open SimpleGraph
open Ramsey552.CutIncidence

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

/-- In any selected vertex set, two distinct vertices have at most one common neighbor. -/
theorem filtered_codegree_le_one [DecidableRel G.Adj] (S : Finset V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) {a b : V} (hab : a ≠ b) :
    (S.filter (fun x => G.Adj a x ∧ G.Adj b x)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  exact common_neighbor_unique G hC4 hab hx'.1 hx'.2 hy'.1 hy'.2

/-- Incidence between injectively enumerated vertex sets is rectangle-free.
The two sets can overlap. -/
theorem rectangle_free [DecidableRel G.Adj] (hC4 : ¬ (cycleGraph 4).IsContained G)
    (t s : Nat) (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v) :
    RectangleFree t s (fun i u => decide (G.Adj (row i) (column u))) := by
  intro i j hij hj u v huv hv hiu hiv hju hjv
  apply hc u v huv hv
  exact common_neighbor_unique G hC4 (hr i j hij hj)
    (of_decide_eq_true hiu) (of_decide_eq_true hju)
    (of_decide_eq_true hiv) (of_decide_eq_true hjv)

/-- Let e count the adjacency incidences from t distinct rows into s distinct
columns. Each pair of rows has at most one common neighbor among the columns. -/
theorem cut_square [DecidableRel G.Adj] (hC4 : ¬ (cycleGraph 4).IsContained G)
    (t s : Nat) (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v) :
    let e := total s (col t (fun i u => decide (G.Adj (row i) (column u))))
    e*e ≤ (s:Int)*(e + (t:Int)*(t-1)) :=
  edgeQuadratic t s _ (rectangle_free G hC4 t s row column hr hc)

/-- A lower bound on every row degree forces a lower bound on the size of
the column set. -/
theorem neighbor_expansion [DecidableRel G.Adj] (hC4 : ¬ (cycleGraph 4).IsContained G)
    (t s : Nat) (d : Int) (ht : 0 < t) (hd : 0 ≤ d) (row column : Nat → V)
    (hr : ∀ i j, i < j → j < t → row i ≠ row j)
    (hc : ∀ u v, u < v → v < s → column u ≠ column v)
    (hrow : ∀ i < t, d ≤ total s (fun u => bit (decide (G.Adj (row i) (column u))))) :
    d*d*(t:Int) ≤ (s:Int)*(d+(t:Int)-1) :=
  neighborhoodExpansion t s d ht hd _ (rectangle_free G hC4 t s row column hr hc) hrow

end Ramsey552.GraphCut

#print axioms Ramsey552.GraphCut.filtered_codegree_le_one
#print axioms Ramsey552.GraphCut.rectangle_free
#print axioms Ramsey552.GraphCut.cut_square
#print axioms Ramsey552.GraphCut.neighbor_expansion
