import CoverageInduction
import RootedEmbedding

namespace Erdos132.Coverage
open Erdos132.PatternRestriction

/-- A complete interval of encoded rows covers every actual function giving
the new site's colours, including rows on a relabelled parent. -/
theorem embeddings_of_rooted_range {n k : Nat} (sites codes : Fin k → Nat)
    (eligible : Fin k → Bool) (parent : Nat)
    (allRows : Batch.Range sites codes eligible n parent 0 (4^n))
    (r : Fin n → Fin 4) :
    ∃ id, eligible id = true ∧
      Nonempty (Embedding (packed (sites id) (codes id)) (addRow (packed n parent) r)) := by
  have enc := allRows (encodeRow n r) (encodeRow_lt n r)
  simp only [Nat.zero_add] at enc
  obtain ⟨id, accepted, w, certificate⟩ := enc
  have embedding := rootedEmbedding certificate
  have decode : (fun i : Fin n => digit (encodeRow n r) i.val) = r :=
    funext (digit_encodeRow n r)
  rw [decode] at embedding
  exact ⟨id, accepted, ⟨embedding⟩⟩

/-- The numeric rooted interval and the catalogue's geometric exclusions
suffice for the next stage of the arbitrary-colouring induction. -/
theorem step_of_rooted_ranges {n k : Nat} {keep : Nat → Nat → Prop}
    (sites codes : Fin k → Nat) (eligible : Fin k → Bool)
    (previous : ∀ c : Colouring n 4, Realizable c → HasRepresentative keep c)
    (allRows : ∀ parent, keep n parent → Batch.Range sites codes eligible n parent 0 (4^n))
    (splitModel : ∀ id, eligible id = true → (¬ Realizable (packed (sites id) (codes id))) ∨
      sites id = n+1 ∧ keep (n+1) (codes id))
    (d : Colouring (n+1) 4) (realized : Realizable d) : HasRepresentative keep d := by
  apply step previous _ d realized
  intro parent hp row actual
  obtain ⟨id, accepted, ⟨embedding⟩⟩ :=
    embeddings_of_rooted_range sites codes eligible parent (allRows parent hp) row
  rcases splitModel id accepted with excluded | ⟨size, retained⟩
  · exact (excluded (restrict_realization embedding actual)).elim
  · refine ⟨codes id, retained, ?_⟩
    simpa only [size] using
      (show Nonempty (Embedding (packed (sites id) (codes id)) _) from ⟨embedding⟩)

end Erdos132.Coverage

#print axioms Erdos132.Coverage.embeddings_of_rooted_range
#print axioms Erdos132.Coverage.step_of_rooted_ranges
