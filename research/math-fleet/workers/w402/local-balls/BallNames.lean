import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-! A finite graph ball can use ten slots even if it has fewer than ten
vertices. Out-of-range slots have no edges, so padding introduces no cycles. -/
namespace W402.BallNames
open SimpleGraph

noncomputable def complete {V : Type*} [DecidableEq V] (stemNames : List V) (ball : Finset V) : List V :=
  stemNames ++ ball.toList.filter (fun v => decide (v ∉ stemNames))

theorem mem_complete {V : Type*} [DecidableEq V] {stemNames : List V} {ball : Finset V}
    (inside : ∀ v ∈ stemNames, v ∈ ball) (v : V) :
    v ∈ complete stemNames ball ↔ v ∈ ball := by
  change v ∈ stemNames ++ _ ↔ _
  rw [List.mem_append]
  constructor
  · rintro (old | fresh)
    · exact inside v old
    · exact Finset.mem_toList.mp (List.mem_filter.mp fresh).1
  · intro member
    by_cases old : v ∈ stemNames
    · exact Or.inl old
    · exact Or.inr (List.mem_filter.mpr ⟨Finset.mem_toList.mpr member,decide_eq_true old⟩)

theorem nodup_complete {V : Type*} [DecidableEq V] (stemNames : List V) (ball : Finset V)
    (distinct : stemNames.Nodup) : (complete stemNames ball).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨distinct,ball.nodup_toList.filter _,?_⟩
  intro a ha b hb equal
  obtain absent := of_decide_eq_true (List.mem_filter.mp hb).2
  exact absent (equal ▸ ha)

theorem length_complete {V : Type*} [DecidableEq V] (stemNames : List V) (ball : Finset V)
    (distinct : stemNames.Nodup) (inside : ∀ v ∈ stemNames, v ∈ ball) :
    (complete stemNames ball).length = ball.card := by
  have all : (complete stemNames ball).toFinset = ball := by
    ext v
    rw [List.mem_toFinset]
    exact mem_complete inside v
  rw [← List.toFinset_card_of_nodup (nodup_complete stemNames ball distinct),all]

def indexed {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (names : List V) (x y : Nat) : Bool :=
  match names[x]?,names[y]? with
  | some a,some b => decide (G.Adj a b)
  | _,_ => false

theorem indexed_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (names : List V) (x y : Nat) :
    indexed G names x y = true ↔ ∃ a b, names[x]? = some a ∧ names[y]? = some b ∧ G.Adj a b := by
  cases first : names[x]? <;> cases second : names[y]? <;> simp [indexed,first,second]

theorem indexed_bounds {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {names : List V} {x y : Nat} (edge : indexed G names x y = true) :
    x < names.length ∧ y < names.length := by
  obtain ⟨a,b,first,second,_⟩ := (indexed_iff G names x y).mp edge
  obtain ⟨hx, _⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨hy, _⟩ := List.getElem?_eq_some_iff.mp second
  exact ⟨hx,hy⟩

theorem indexed_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {names : List V} {x y : Nat} (fallback : V) (edge : indexed G names x y = true) :
    G.Adj (names[x]?.getD fallback) (names[y]?.getD fallback) := by
  obtain ⟨a,b,first,second,adj⟩ := (indexed_iff G names x y).mp edge
  simpa only [first,second,Option.getD_some] using adj

theorem indexed_symmetric {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (names : List V) (x y : Nat) : indexed G names x y = indexed G names y x := by
  apply Bool.eq_iff_iff.mpr
  rw [indexed_iff,indexed_iff]
  constructor <;> rintro ⟨a,b,first,second,h⟩ <;> exact ⟨b,a,second,first,h.symm⟩

end W402.BallNames
#print axioms W402.BallNames.mem_complete
#print axioms W402.BallNames.nodup_complete
#print axioms W402.BallNames.length_complete
#print axioms W402.BallNames.indexed_iff
#print axioms W402.BallNames.indexed_bounds
#print axioms W402.BallNames.indexed_real
#print axioms W402.BallNames.indexed_symmetric
