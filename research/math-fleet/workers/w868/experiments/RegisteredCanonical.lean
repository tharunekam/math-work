import W868Draft.CanonicalSwapRows
import W868Draft.RegistryWord

namespace W868.CriticalBlocks

open W868.SatProfiles

private theorem word_center (p : Profile) (i : Nat) :
    (profileWord p)[i]? = some none ↔ i=0 := by
  cases i <;> simp [profileWord,List.getElem?_map]

/-- A single numbering simultaneously satisfies every prescribed unit literal
and every row-swap symmetry condition in its registered DIMACS input. -/
theorem registered_canonical_numbering {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (c : V → Fin 4)
    (off : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (seen : ∀ i : Fin 4, ∃ y, G.Adj v y ∧ c y = i)
    (order : Fintype.card V = 11 ∨ Fintype.card V = 12 ∨ Fintype.card V = 13)
    (budget : Fintype.card V * Nat.card (G.neighborSet v) ≤ 56) :
    ∃ (p : Profile) (f : Fin (Fintype.card V) ≃ V), p ∈ registry (Fintype.card V) ∧
      (∀ i : Fin (Fintype.card V), i.val=0 → f i=v) ∧
      (∀ (x y : Fin (Fintype.card V)) (b : Bool), prescribed p x.val y.val = some b →
        (G.Adj (f x) (f y) ↔ b=true)) ∧
      ∀ i j : Fin (Fintype.card V), i<j → (profileWord p)[i.val]? = (profileWord p)[j.val]? →
        ∀ k : Fin (Fintype.card V), k ≠ i → k ≠ j →
        (∀ a < k, a ≠ i → a ≠ j → (G.Adj (f i) (f a) ↔ G.Adj (f j) (f a))) →
        G.Adj (f j) (f k) → G.Adj (f i) (f k) := by
  classical
  obtain ⟨p,f,listed,center,fixed⟩ := registered_fixed_entries G v c off seen order budget
  let tag (i : Fin (Fintype.card V)) := (profileWord p)[i.val]?
  let A (i j : Fin (Fintype.card V)) := decide (G.Adj (f i) (f j))
  have holds (i j) : A i j=true ↔ G.Adj (f i) (f j) := by simp [A]
  have sym (i j) : A i j = A j i := Bool.eq_iff_iff.mpr
    ⟨fun h => (holds j i).mpr ((holds i j).mp h).symm,
     fun h => (holds i j).mpr ((holds j i).mp h).symm⟩
  have diag (i) : A i i = false := by simp [A]
  obtain ⟨perm,keeps,rows⟩ := canonical_swap_rows tag A sym diag
  have same (x) : (profileWord p)[(perm x).val]? = (profileWord p)[x.val]? := keeps x
  let g := perm.trans f
  refine ⟨p,g,listed,?_,?_,?_⟩
  · intro x zero
    apply center
    exact (word_center p _).mp ((same x).trans ((word_center p _).mpr zero))
  · intro x y b h
    apply fixed (perm x) (perm y) b
    simpa only [prescribed,same] using h
  · intro i j ij group k ki kj before edge
    apply (holds (perm i) (perm k)).mp
    apply rows i j ij group k ki kj _ ((holds (perm j) (perm k)).mpr edge)
    intro a ha ai aj
    exact Bool.eq_iff_iff.mpr ((holds _ _).trans ((before a ha ai aj).trans (holds _ _).symm))

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.registered_canonical_numbering
