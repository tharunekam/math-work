import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Choose

namespace W61OmegaBlockSelection

open Set

universe u v

/-- Simultaneously choose cofinally many independent vertices in each of a
countable system of rows. Only finite sets of earlier independent choices
have to be avoided. -/
theorem cofinal_selection {I : Type u} [Countable I] [Nonempty I] {V : Type v}
    (G : SimpleGraph V) (row : I → ℕ → V)
    (fresh : ∀ (i : I) (k : ℕ) (F : Finset V), G.IsIndepSet (F : Set V) →
      ∃ m ≥ k, ∀ x ∈ F, ¬G.Adj x (row i m)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ (i : I) (k : ℕ), ∃ m ≥ k, row i m ∈ S := by
  classical
  obtain ⟨schedule, onto⟩ := exists_surjective_nat (I × ℕ)
  let State := {F : Finset V // G.IsIndepSet (F : Set V)}
  have pick (n : ℕ) (q : State) := fresh (schedule n).1 (schedule n).2 q.val q.property
  choose coord large safe using pick
  let vertex (n : ℕ) (q : State) := row (schedule n).1 (coord n q)
  let step (n : ℕ) (q : State) : State := ⟨insert (vertex n q) q.val, by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun adj => safe n q y hy adj.symm
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact safe n q x hx
      · exact q.property hx hy hxy⟩
  let states : ℕ → State := Nat.rec ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩ step
  have next (n : ℕ) : (states (n+1)).val = insert (vertex n (states n)) (states n).val := rfl
  have inc : Monotone (fun n => (states n).val) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [next]
    exact Finset.subset_insert _ _
  let S : Set V := {x | ∃ n : ℕ, x ∈ (states n).val}
  refine ⟨S, ?_, ?_⟩
  · rintro x ⟨n, hx⟩ y ⟨m, hy⟩ hxy
    exact (states (max n m)).property (inc (le_max_left _ _) hx)
      (inc (le_max_right _ _) hy) hxy
  · intro i k
    obtain ⟨n, hn⟩ := onto (i,k)
    refine ⟨coord n (states n), ?_, n+1, ?_⟩
    · simpa [hn] using large n (states n)
    · rw [next]
      have hv : vertex n (states n) = row i (coord n (states n)) := by simp [vertex, hn]
      rw [hv]
      exact Finset.mem_insert_self _ _

/-- On lexicographically ordered omega blocks, the simultaneous selection
contains an order-embedded independent copy of the entire block order. -/
theorem independent_copy {I : Type u} [LinearOrder I] [Countable I] [Nonempty I]
    (G : SimpleGraph (I ×ₗ ℕ))
    (fresh : ∀ (i : I) (k : ℕ) (F : Finset (I ×ₗ ℕ)), G.IsIndepSet (F : Set (I ×ₗ ℕ)) →
      ∃ m ≥ k, ∀ x ∈ F, ¬G.Adj x (toLex (i,m))) :
    ∃ f : (I ×ₗ ℕ) → (I ×ₗ ℕ), StrictMono f ∧ G.IsIndepSet (Set.range f) := by
  classical
  obtain ⟨S, ind, rows⟩ := cofinal_selection G (fun i n => toLex (i,n)) fresh
  choose pick bound inside using rows
  let seq (i : I) : ℕ → ℕ := Nat.rec (pick i 0) (fun _ n => pick i (n+1))
  have inc (i : I) : StrictMono (seq i) :=
    strictMono_nat_of_lt_succ (fun n => (Nat.lt_succ_self _).trans_le (bound i (seq i n + 1)))
  have mem (i : I) (n : ℕ) : toLex (i, seq i n) ∈ S := by
    cases n with
    | zero => exact inside i 0
    | succ n => exact inside i (seq i n + 1)
  let f (x : I ×ₗ ℕ) := toLex ((ofLex x).1, seq (ofLex x).1 (ofLex x).2)
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    rcases Prod.Lex.lt_iff.mp h with lt | ⟨eq, lt⟩
    · exact Prod.Lex.lt_iff.mpr (Or.inl lt)
    · apply Prod.Lex.lt_iff.mpr
      refine Or.inr ⟨eq, ?_⟩
      change seq (ofLex x).1 (ofLex x).2 < seq (ofLex y).1 (ofLex y).2
      rw [eq]
      exact inc _ lt
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact ind (mem (ofLex x).1 (ofLex x).2) (mem (ofLex y).1 (ofLex y).2) hxy

/-- Bounded neighborhoods in each individual omega block suffice. The bounds
may depend both on the vertex and on the block. -/
theorem copy_of_bounded_sections {I : Type u} [LinearOrder I] [Countable I] [Nonempty I]
    (G : SimpleGraph (I ×ₗ ℕ))
    (bounded : ∀ (x : I ×ₗ ℕ) (i : I), ∃ b : ℕ, ∀ m ≥ b, ¬G.Adj x (toLex (i,m))) :
    ∃ f : (I ×ₗ ℕ) → (I ×ₗ ℕ), StrictMono f ∧ G.IsIndepSet (Set.range f) := by
  classical
  choose bound safe using bounded
  apply independent_copy
  intro i k F _
  let upper := F.sup (fun x => bound x i)
  refine ⟨max k upper, le_max_left _ _, ?_⟩
  intro x hx
  have below : bound x i ≤ upper := Finset.le_sup (f := fun y => bound y i) hx
  exact safe x i _ (below.trans (le_max_right _ _))

end W61OmegaBlockSelection
