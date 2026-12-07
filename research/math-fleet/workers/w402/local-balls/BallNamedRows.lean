import BallNames
import BallRows

/-! Recover a fixed matrix row from the actual finite neighborhood and a
list of distinct labels. This also handles every padding slot. -/
namespace W402.BallNamedRows
open SimpleGraph W402.BallNames W402.BallModel W402.BallRows

noncomputable def images {V : Type*} [DecidableEq V] (names : List V) (ids : List Nat) : Finset V :=
  (ids.filterMap (fun i => names[i]?)).toFinset

theorem same_index {V : Type*} {names : List V} (distinct : names.Nodup)
    {i j : Nat} {w : V} (a : names[i]? = some w) (b : names[j]? = some w) : i = j := by
  obtain ⟨hi,atI⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,atJ⟩ := List.getElem?_eq_some_iff.mp b
  have equal : names.get ⟨i,hi⟩ = names.get ⟨j,hj⟩ := atI.trans atJ.symm
  exact congrArg Fin.val (distinct.injective_get equal)

theorem row_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (names : List V) (distinct : names.Nodup)
    (ids : List Nat) (present : ∀ j ∈ ids, j < names.length) (i : Nat)
    (v : V) (atI : names[i]? = some v) (neighbors : G.neighborFinset v = images names ids) (j : Nat) :
    indexed G names i j = true ↔ j ∈ ids := by
  constructor
  · intro yes
    obtain ⟨u,w,first,second,edge⟩ := (indexed_iff G names i j).mp yes
    have equal : u = v := Option.some.inj (first.symm.trans atI)
    have member := (G.mem_neighborFinset v w).mpr (equal ▸ edge)
    rw [neighbors] at member
    have inList : w ∈ ids.filterMap (fun k => names[k]?) := List.mem_toFinset.mp member
    obtain ⟨k,inside,atK⟩ := List.mem_filterMap.mp inList
    exact same_index distinct atK second ▸ inside
  · intro inIds
    have bound := present j inIds
    have atJ : names[j]? = some names[j] := getElem?_pos names j bound
    have member : names[j] ∈ images names ids := List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨j,inIds,atJ⟩)
    have edge := (G.mem_neighborFinset v names[j]).mp (neighbors.symm ▸ member)
    exact (indexed_iff G names i j).mpr ⟨v,names[j],atI,atJ,edge⟩

def FixedRows {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (names : List V) (triangle : Bool) : Prop :=
  ∀ i : Fin 3, ∀ j : Nat, indexed G names i.val j = true ↔ j ∈ row triangle i.val

theorem fixed_to_stem {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (names : List V) {triangle : Bool} (fixed : FixedRows G names triangle)
    (x y : Nat) (hx : x < 10) (hy : y < 10) (small : ¬ 3 ≤ min x y) :
    indexed G names x y = stem triangle (x,y) := by
  have leading (a b : Nat) (ha : a < 3) (hb : b < 10) :
      indexed G names a b = stem triangle (a,b) := by
    rw [← row_stem triangle ⟨a,ha⟩ ⟨b,hb⟩]
    apply Bool.eq_iff_iff.mpr
    exact (fixed ⟨a,ha⟩ b).trans (decide_eq_true_eq.symm)
  by_cases early : x < 3
  · exact leading x y early hy
  · have near : y < 3 := by
      by_contra late
      exact small (Nat.le_min.mpr ⟨by omega, by omega⟩)
    rw [indexed_symmetric G names x y,leading y x near hx]
    simp only [stem,Nat.min_comm y x,Nat.max_comm y x]

end W402.BallNamedRows
#print axioms W402.BallNamedRows.same_index
#print axioms W402.BallNamedRows.row_iff
#print axioms W402.BallNamedRows.fixed_to_stem
