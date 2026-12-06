import FiniteNeighbors

namespace OrdinalRay

universe u

/-- A locally finite graph admits an independent sequence hitting each of a prescribed
sequence of infinite sets at its prescribed step. Sets may repeat or overlap. -/
theorem independent_schedule {V : Type u} (G : SimpleGraph V)
    (T : ℕ → Set V) (large : ∀ n, (T n).Infinite)
    (finiteNeighbors : ∀ v, (G.neighborSet v).Finite) :
    ∃ f : ℕ → V, (∀ n, f n ∈ T n) ∧ Function.Injective f ∧
      ∀ i j, i < j → ¬ G.Adj (f i) (f j) := by
  classical
  let forbidden (s : Finset V) := s ∪ s.biUnion (fun v => (finiteNeighbors v).toFinset)
  let pick (n : ℕ) (s : Finset V) := ((large n).exists_notMem_finset (forbidden s)).choose
  have spec (n) (s : Finset V) : pick n s ∈ T n ∧ pick n s ∉ forbidden s :=
    ((large n).exists_notMem_finset (forbidden s)).choose_spec
  let seen : ℕ → Finset V := Nat.rec ∅ (fun n s => insert (pick n s) s)
  let f (n : ℕ) := pick n (seen n)
  have step (n : ℕ) : seen (n + 1) = insert (f n) (seen n) := rfl
  have mono : Monotone seen := monotone_nat_of_le_succ (fun n => by
    rw [step]
    exact Finset.subset_insert _ _)
  have earlier (i j : ℕ) (h : i < j) : f i ∈ seen j :=
    mono (Nat.succ_le_of_lt h) (show f i ∈ seen (i + 1) by rw [step]; exact Finset.mem_insert_self _ _)
  have different (i j : ℕ) (h : i < j) : f i ≠ f j := by
    intro e
    apply (spec j (seen j)).2
    apply Finset.mem_union_left
    change f j ∈ seen j
    rw [← e]
    exact earlier i j h
  refine ⟨f, fun n => (spec n (seen n)).1, ?_, ?_⟩
  · intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (different i j h e).elim
    · exact h
    · exact (different j i h e.symm).elim
  · intro i j hij hadj
    apply (spec j (seen j)).2
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨f i, earlier i j hij, (finiteNeighbors (f i)).mem_toFinset.mpr hadj⟩)

end OrdinalRay

#print axioms OrdinalRay.independent_schedule
