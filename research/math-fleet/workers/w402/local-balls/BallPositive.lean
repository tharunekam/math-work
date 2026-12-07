import BallNamedRows
import BallDegrees
import BallLabels

/-! The positive frontier and outer clauses of the ten-slot table follow
from the physical degrees inside the radius-four ball. -/
namespace W402.BallPositive
open SimpleGraph W402.BallNames W402.BallRows W402.BallModel W402.BallNamedRows W402.BallLabels

private theorem front_entry {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (connected : G.Connected) (root : V) (names : List V) {t : Bool} (fixed : FixedRows G names t)
    (first : names[0]? = some root) {x : Nat} (member : x ∈ frontier t) :
    ∃ v, names[x]? = some v ∧ G.dist root v ≤ 2 := by
  obtain ⟨_,bound⟩ := front_bounds member
  have shape := touching_front t ⟨x,bound⟩ member
  let p := parent t x
  have near : p = 1 ∨ p = 2 := shape.1
  have hp : p < 3 := by omega
  have used : x ∈ row t p := of_decide_eq_true ((shape.2 ⟨p,hp⟩).trans (decide_eq_true rfl))
  obtain ⟨u,v,atP,atX,uv⟩ := (indexed_iff G names p x).mp ((fixed ⟨p,hp⟩ x).mpr used)
  have rootRow : p ∈ row t 0 := by rcases near with h | h <;> simp [row,h]
  obtain ⟨r,w,atZero,atW,rwEdge⟩ := (indexed_iff G names 0 p).mp ((fixed 0 p).mpr rootRow)
  have rEq : r = root := Option.some.inj (atZero.symm.trans first)
  have wEq : w = u := Option.some.inj (atW.symm.trans atP)
  have ru : G.Adj root u := rEq ▸ wEq ▸ rwEdge
  have tri : G.dist root v ≤ G.dist root u + G.dist u v := connected.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr ru, SimpleGraph.dist_eq_one_iff_adj.mpr uv] at tri
  exact ⟨v,atX,tri⟩

theorem front_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (connected : G.Connected) (root : V) (names : List V) (distinct : names.Nodup) (cap : names.length ≤ 10)
    {t : Bool} (fixed : FixedRows G names t) (first : names[0]? = some root)
    (degree : ∀ v, v ≠ root → G.dist root v < 4 → 3 ≤ G.degree v)
    (covered : ∀ v, G.dist root v < 4 → ∀ w, G.Adj v w → w ∈ names)
    (x : Nat) (front : x ∈ frontier t) (omitted : Nat) :
    ∃ y ∈ candidates x [omitted], indexed G names x y = true := by
  obtain ⟨v,atX,near⟩ := front_entry G connected root names fixed first front
  obtain ⟨low,high⟩ := front_bounds front
  have away : v ≠ root := by
    intro equal
    have index := same_index distinct (equal ▸ atX) first
    omega
  let val := fun i : Nat => names[i]?.getD root
  apply BallDegrees.choose_slot G names root v x [omitted] (val (parent t x)) (val omitted)
    cap atX (degree v away (by omega)) (covered v (by omega))
  · intro j early edge
    have rev : indexed G names j x = true := (indexed_symmetric G names j x).trans edge
    have yes := (fixed ⟨j,early⟩ x).mp rev
    have identity := (touching_front t ⟨x,high⟩ front).2 ⟨j,early⟩
    have eq : j = parent t x := of_decide_eq_true (identity.symm.trans (decide_eq_true yes))
    exact Finset.mem_insert.mpr (Or.inl (congrArg val eq))
  · intro j blocked
    have eq : j = omitted := List.mem_singleton.mp blocked
    exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg val eq))

theorem outer_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (connected : G.Connected) (root : V) (names : List V) (distinct : names.Nodup) (cap : names.length ≤ 10)
    {t : Bool} (fixed : FixedRows G names t) (first : names[0]? = some root)
    (degree : ∀ v, v ≠ root → G.dist root v < 4 → 3 ≤ G.degree v)
    (covered : ∀ v, G.dist root v < 4 → ∀ w, G.Adj v w → w ∈ names)
    (x : Nat) (slot : x ∈ slots) (outside : x ∉ frontier t) (f : Nat) (front : f ∈ frontier t)
    (live : indexed G names x f = true) (omitted : Nat) :
    ∃ y ∈ candidates x [f,omitted], indexed G names x y = true := by
  obtain ⟨u,atF,close⟩ := front_entry G connected root names fixed first front
  obtain ⟨v,w,atX,atW,actual⟩ := (indexed_iff G names x f).mp live
  have equal : w = u := Option.some.inj (atW.symm.trans atF)
  have uv : G.Adj u v := equal ▸ actual.symm
  have tri : G.dist root v ≤ G.dist root u + G.dist u v := connected.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr uv] at tri
  obtain ⟨low,high⟩ := slot_bounds slot
  have away : v ≠ root := by
    intro toRoot
    have index := same_index distinct (toRoot ▸ atX) first
    omega
  let val := fun i : Nat => names[i]?.getD root
  apply BallDegrees.choose_slot G names root v x [f,omitted] (val f) (val omitted)
    cap atX (degree v away (by omega)) (covered v (by omega))
  · intro j early edge
    have rev : indexed G names j x = true := (indexed_symmetric G names j x).trans edge
    exact (outside_front t ⟨x,high⟩ slot outside ⟨j,early⟩ ((fixed ⟨j,early⟩ x).mp rev)).elim
  · intro j blocked
    rcases List.mem_cons.mp blocked with equalJ | last
    · exact Finset.mem_insert.mpr (Or.inl (congrArg val equalJ))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg val (List.mem_singleton.mp last)))

end W402.BallPositive
#print axioms W402.BallPositive.front_degree
#print axioms W402.BallPositive.outer_degree
