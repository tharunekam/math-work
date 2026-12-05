import EarlyPolicy
import CoverageBaseGeometry
import RootedRangeInduction

namespace Erdos132.Coverage.EarlyGeometry

open Erdos132.PatternRestriction
open Erdos132.Coverage.Catalogue
open Erdos132.Coverage.EarlyPolicy

def Keep (n code : Nat) : Prop :=
  ∃ id : Id, sites id = n ∧ codes id = code ∧ accepted n id = true

abbrev Exclusions :=
  ∀ id : Id, ReducedExcluded.excluded id = true → ¬ Realizable (packed (sites id) (codes id))

abbrev Ranges (n : Nat) :=
  ∀ id : Id, sites id = n → kept id = true →
    Batch.Range sites codes (eligible (n+1)) n (codes id) 0 (4^n)

private theorem exclusion_at {m n c d : Nat} (size : m = n) (code : c = d)
    (excluded : ¬ Realizable (packed m c)) : ¬ Realizable (packed n d) := by
  subst n
  subst d
  exact excluded

/-- Every realizable four-site colouring has a retained representative. -/
theorem four (exclude : Exclusions) (d : Colouring 4 4) (hd : Realizable d) :
    HasRepresentative Keep d := by
  apply base_of_checked Base.model Base.covered _ d hd
  intro j
  obtain ⟨size, code, bad | good⟩ := base_lookup j
  · left
    exact exclusion_at size code (exclude (baseId j) bad)
  · exact Or.inr ⟨baseId j, size, code, good⟩

/-- A candidate row witness embeds its sites into the actual next stage.
This size bound eliminates catalogue entries too large to occur there. -/
theorem next {n : Nat} (parentIsStrict : n ≠ 6) (exclude : Exclusions)
    (previous : ∀ d : Colouring n 4, Realizable d → HasRepresentative Keep d)
    (rows : Ranges n)
    (answer : ∀ i : Id, eligible (n+1) i = true → sites i ≤ n+1 →
      ReducedExcluded.excluded i = true ∨ sites i = n+1 ∧ accepted (n+1) i = true)
    (d : Colouring (n+1) 4) (realized : Realizable d) : HasRepresentative Keep d := by
  apply step previous _ d realized
  intro code keep row actual
  obtain ⟨parent, hsize, hcode, hkeep⟩ := keep
  have good : kept parent = true := by
    simpa only [accepted, if_neg parentIsStrict] using hkeep
  have range := rows parent hsize good
  rw [hcode] at range
  obtain ⟨id, ok, ⟨embed⟩⟩ := embeddings_of_rooted_range sites codes (eligible (n+1)) code range row
  have small : sites id ≤ n+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective embed.site embed.site.injective
  rcases answer id ok small with marked | ⟨size, retained⟩
  · exact (exclude id marked (restrict_realization embed actual)).elim
  · refine ⟨codes id, ⟨id, size, rfl, retained⟩, ?_⟩
    simpa only [size] using
      (show Nonempty (Embedding (packed (sites id) (codes id)) _) from ⟨embed⟩)

theorem five (exclude : Exclusions) (first : Ranges 4)
    (d : Colouring 5 4) (realized : Realizable d) : HasRepresentative Keep d :=
  next (n := 4) (by decide) exclude (four exclude) first
    (fun i => (all_answers i).1) d realized

/-- The final representative has exactly the input predicate for the
six-to-nine profile join, which ranges over 4,925 catalogue entries. -/
theorem six (exclude : Exclusions) (first : Ranges 4) (second : Ranges 5)
    (d : Colouring 6 4) (realized : Realizable d) :
    ∃ id : Id, sites id = 6 ∧ ReducedExcluded.excluded id = false ∧
      Nonempty (Embedding (packed 6 (codes id)) d) := by
  have reps := next (n := 5) (by decide) exclude (five exclude first) second
    (fun i => (all_answers i).2) d realized
  obtain ⟨code, ⟨id, size, hcode, retained⟩, embed⟩ := reps
  refine ⟨id, size, ?_, ?_⟩
  · simpa [accepted] using retained
  · simpa only [hcode] using embed

end Erdos132.Coverage.EarlyGeometry

#print axioms Erdos132.Coverage.EarlyGeometry.four
#print axioms Erdos132.Coverage.EarlyGeometry.next
#print axioms Erdos132.Coverage.EarlyGeometry.five
#print axioms Erdos132.Coverage.EarlyGeometry.six
