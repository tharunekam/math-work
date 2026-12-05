import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Ordered incidences of a leaf graph. Removing a vertex of degree at most
one preserves the inequality needed to extract a branching two-core. -/

namespace W141.LeafPaths

open SimpleGraph Finset

section

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edgeWeight (u v : V) : ℕ := if G.Adj u v then 1 else 0

def degreeIn (S : Finset V) (v : V) : ℕ := ∑ w ∈ S, edgeWeight G v w

def incidence (S T : Finset V) : ℕ := ∑ v ∈ S, degreeIn G T v

theorem edgeWeight_symm (u v : V) : edgeWeight G u v = edgeWeight G v u := by
  by_cases h : G.Adj u v
  · simp [edgeWeight, h, h.symm]
  · have reverse : ¬ G.Adj v u := fun edge => h edge.symm
    simp [edgeWeight, h, reverse]

theorem degreeIn_eq_card (S : Finset V) (v : V) :
    degreeIn G S v = (S.filter (G.Adj v)).card := by
  unfold degreeIn edgeWeight
  rw [← Finset.sum_filter]
  simp

theorem incidence_symm (S T : Finset V) : incidence G S T = incidence G T S := by
  unfold incidence degreeIn
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => edgeWeight_symm G w v))

theorem degreeIn_insert {S : Finset V} {u : V} (hu : u ∉ S) (v : V) :
    degreeIn G (insert u S) v = edgeWeight G v u + degreeIn G S v := by
  simp [degreeIn, hu]

theorem incidence_insert {S : Finset V} {u : V} (hu : u ∉ S) :
    incidence G (insert u S) (insert u S) = incidence G S S + 2 * degreeIn G S u := by
  unfold incidence
  rw [Finset.sum_insert hu]
  simp only [degreeIn_insert G hu, Finset.sum_add_distrib]
  have zero : edgeWeight G u u = 0 := by simp [edgeWeight]
  have reversed : (∑ x ∈ S, edgeWeight G x u) = degreeIn G S u :=
    Finset.sum_congr rfl (fun x _ => edgeWeight_symm G x u)
  rw [zero, reversed]
  omega

/-- If every induced subgraph with minimum degree at least two has maximum
degree at most two, there are at most two ordered incident edges per vertex
on average. -/
theorem sparse_of_no_branching_core (A : Finset V)
    (core : ∀ S ⊆ A, (∀ v ∈ S, 2 ≤ degreeIn G S v) → ∀ v ∈ S, degreeIn G S v ≤ 2) :
    incidence G A A ≤ 2 * A.card := by
  suffices bound : ∀ n (S : Finset V), S ⊆ A → S.card = n →
      incidence G S S ≤ 2 * S.card from bound A.card A (fun _ h => h) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S sub size
    by_cases minimum : ∀ x ∈ S, 2 ≤ degreeIn G S x
    · calc
        incidence G S S ≤ ∑ _ ∈ S, 2 := Finset.sum_le_sum (core S sub minimum)
        _ = 2 * S.card := by simp [mul_comm]
    · push_neg at minimum
      obtain ⟨x, hx, low⟩ := minimum
      let B := S.erase x
      have absent : x ∉ B := by simp [B]
      have restore : insert x B = S := Finset.insert_erase hx
      have less : B.card < n := by
        rw [← size]
        exact Finset.card_erase_lt_of_mem hx
      have inductionBound := ih B.card less B (fun _ h => sub (Finset.mem_of_mem_erase h)) rfl
      have count := incidence_insert G absent
      have card := Finset.card_insert_of_notMem absent
      have unchanged := degreeIn_insert G absent x
      rw [restore] at count card unchanged
      have zero : edgeWeight G x x = 0 := by simp [edgeWeight]
      omega

end

end W141.LeafPaths
