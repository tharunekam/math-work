import BallNames
import BallModel
import RootBalls

/-! Three physical neighbors suffice after excluding two real vertices.
In the padded array this gives every frontier and outer degree clause. -/
namespace W402.BallDegrees
open SimpleGraph W402.BallNames W402.BallModel

theorem choose_slot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (names : List V) (fallback v : V)
    (x : Nat) (excluded : List Nat) (blockA blockB : V) (cap : names.length ≤ 10)
    (center : names[x]? = some v) (degree : 3 ≤ G.degree v)
    (covered : ∀ w, G.Adj v w → w ∈ names)
    (leading : ∀ j, j < 3 → indexed G names x j = true →
      names[j]?.getD fallback ∈ ({blockA,blockB} : Finset V))
    (blocked : ∀ j ∈ excluded, names[j]?.getD fallback ∈ ({blockA,blockB} : Finset V)) :
    ∃ j ∈ candidates x excluded, indexed G names x j = true := by
  have limit : ({blockA,blockB} : Finset V).card < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.lt_of_le_of_lt Finset.card_le_two degree
  obtain ⟨w,adjacent,free⟩ := Finset.exists_mem_notMem_of_card_lt_card limit
  have edge := (G.mem_neighborFinset v w).mp adjacent
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp (covered w edge)
  have image : names[j]?.getD fallback = w := by simp only [atJ,Option.getD_some]
  have physical := (indexed_iff G names x j).mpr ⟨v,w,center,atJ,edge⟩
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp atJ
  have lower : 3 ≤ j := by
    apply Nat.le_of_not_lt
    intro early
    exact free (image ▸ leading j early physical)
  have skip : j ∉ excluded := fun used => free (image ▸ blocked j used)
  have nonloop : j ≠ x := by
    intro equal
    have same : names[x]? = some w := equal ▸ atJ
    exact edge.ne (Option.some.inj (center.symm.trans same))
  have slot : j ∈ slots := by
    simp [slots]
    omega
  exact ⟨j,List.mem_filter.mpr ⟨slot,decide_eq_true ⟨nonloop,skip⟩⟩,physical⟩

theorem interior_covered {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (connected : G.Connected) (root v : V) (radius : Nat) (stemNames : List V)
    (inside : ∀ w ∈ stemNames, w ∈ RootBalls.vertices G root radius)
    (near : G.dist root v < radius) (w : V) (edge : G.Adj v w) :
    w ∈ complete stemNames (RootBalls.vertices G root radius) :=
  (mem_complete inside w).mpr (RootBalls.neighbor_inside connected near edge)

end W402.BallDegrees
#print axioms W402.BallDegrees.choose_slot
#print axioms W402.BallDegrees.interior_covered
