prelude
import Init.Omega
import Init.Data.List.Pairwise
import Init.Data.List.Lemmas

namespace W388GapAdjacency

def differences (sites : List Nat) : List Nat :=
  sites.zipWith (fun a b => b - a) sites.tail

/-- In a nondecreasing list, an increasing pair with no intermediate list value
    occurs at consecutive positions, even when an endpoint is repeated. -/
theorem realized_of_no_between {a b : Nat} (sites : List Nat)
    (sorted : sites.Pairwise (· ≤ ·)) (first : a ∈ sites) (last : b ∈ sites) (rise : a < b)
    (empty : ∀ c ∈ sites, a < c → c < b → False) : b-a ∈ differences sites := by
  induction sites with
  | nil => simp at first
  | cons u us ih =>
    cases us with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at first last
      omega
    | cons v vs =>
      have order := List.pairwise_cons.mp sorted
      have tailB : b ∈ v :: vs := by
        rcases List.mem_cons.mp last with left | right
        · rcases List.mem_cons.mp first with same | after
          · omega
          · have bound := order.1 a after
            omega
        · exact right
      have tailEmpty : ∀ c ∈ v :: vs, a < c → c < b → False := by
        intro c hc
        exact empty c (List.mem_cons_of_mem u hc)
      change b-a ∈ (v-u) :: differences (v::vs)
      rcases List.mem_cons.mp first with head | later
      · have uv : u ≤ v := order.1 v (List.Mem.head vs)
        have vb : v ≤ b := by
          rcases List.mem_cons.mp tailB with eq | after
          · omega
          · exact (List.pairwise_cons.mp order.2).1 b after
        rcases Nat.eq_or_lt_of_le uv with same | inc
        · apply List.mem_cons_of_mem
          have tailA : a ∈ v :: vs := by
            have eq : a = v := by omega
            rw [eq]
            exact List.Mem.head vs
          exact ih order.2 tailA tailB tailEmpty
        · rcases Nat.eq_or_lt_of_le vb with eq | lt
          · apply List.mem_cons.mpr
            exact Or.inl (by omega)
          · exact False.elim (tailEmpty v (List.Mem.head vs) (by omega) lt)
      · exact List.mem_cons_of_mem _ (ih order.2 later tailB tailEmpty)

#print axioms realized_of_no_between

end W388GapAdjacency
