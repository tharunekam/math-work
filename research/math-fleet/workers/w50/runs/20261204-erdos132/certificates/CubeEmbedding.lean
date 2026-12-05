import CoverageCubes
import CoverageExtension

namespace Erdos132.Coverage.Cubes
open Erdos132.PatternRestriction

theorem graphWith_eq_addRow {n : Nat} (parent : Nat) (actual : Fin n → Fin 4) :
    graphWith n parent id actual = addRow (packed n parent) actual := by
  funext i j
  simp only [graphWith, addRow, label, lower, upper, min_def, max_def, id_eq]

def embeddingOfFull {m n parent small word : Nat} {actual : Fin n → Fin 4}
    (h : FullValid m n parent small word actual) :
    Embedding (packed m small) (addRow (packed n parent) actual) where
  site := ⟨site (Nat.zero_lt_succ n) word, h.1⟩
  colour := ⟨colour word, h.2.1⟩
  edges := by
    intro i j hij
    change label (addRow (packed n parent) actual)
      (site (Nat.zero_lt_succ n) word i) (site (Nat.zero_lt_succ n) word j) =
      colour word (label (packed m small) i j)
    have e := h.2.2 i j hij
    rw [graphWith_eq_addRow] at e
    simpa only [label, lower, upper, min_def, max_def] using e

/-- A checked tree returns an actual coloured-subgraph embedding for each row. -/
theorem embeddings_of_checked {n k : Nat} (hk : 0 < k) (sites codes : Fin k → Nat)
    (eligible : Fin k → Bool) (parent : Nat) (t : Tree n)
    (checked : verify hk sites codes eligible parent t (fun _ => none) = true)
    (r : Fin n → Fin 4) : ∃ j : Fin k, eligible j = true ∧
      Nonempty (Embedding (packed (sites j) (codes j)) (addRow (packed n parent) r)) := by
  obtain ⟨j, ok, w, good⟩ := covers hk sites codes eligible parent t checked r
  exact ⟨j, ok, ⟨embeddingOfFull good⟩⟩

/-- At size ten every returned label is an algebraic obstruction. -/
theorem exclude_all_rows_of_checked {n k : Nat} (hk : 0 < k) (sites codes : Fin k → Nat)
    (eligible : Fin k → Bool) (parent : Nat) (t : Tree n)
    (checked : verify hk sites codes eligible parent t (fun _ => none) = true)
    (excluded : ∀ j, eligible j = true → ¬ Realizable (packed (sites j) (codes j)))
    (r : Fin n → Fin 4) : ¬ Realizable (addRow (packed n parent) r) := by
  obtain ⟨j, ok, ⟨e⟩⟩ := embeddings_of_checked hk sites codes eligible parent t checked r
  exact forbidden_subpattern e (excluded j ok)

end Erdos132.Coverage.Cubes

#print axioms Erdos132.Coverage.Cubes.embeddingOfFull

#print axioms Erdos132.Coverage.Cubes.embeddings_of_checked
#print axioms Erdos132.Coverage.Cubes.exclude_all_rows_of_checked
