import FormalConjectures.ErdosProblems.«712»
import Mathlib.Tactic

namespace FleetHelpers.Codegree

variable {V : Type*} [DecidableEq V]

/-- Four distinct vertices supporting all four triples form a registered complete hypergraph. -/
theorem complete_of_four_triples {H : Finset (Finset V)} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (abc : ({a, b, c} : Finset V) ∈ H) (abd : ({a, b, d} : Finset V) ∈ H)
    (acd : ({a, c, d} : Finset V) ∈ H) (bcd : ({b, c, d} : Finset V) ∈ H) :
    H.ContainsCompleteHypergraph 3 4 := by
  classical
  have four : ({a, b, c, d} : Finset V).card = 4 := by
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  refine ⟨{a, b, c, d}, four, ?_⟩
  intro E hE
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hE
  have hfilter : E = ({a, b, c, d} : Finset V).filter (fun x => x ∈ E) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr ⟨hsub hx, hx⟩
    · intro hx
      exact (Finset.mem_filter.mp hx).2
  by_cases ha : a ∈ E <;> by_cases hb : b ∈ E <;>
    by_cases hc : c ∈ E <;> by_cases hd : d ∈ E
  all_goals
    simp [Finset.filter_insert, ha, hb, hc, hd] at hfilter
    rw [hfilter] at hcard ⊢
    first
    | assumption
    | simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd] at hcard

end FleetHelpers.Codegree
