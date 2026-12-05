import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers

/-- Enumerate exactly the forbidden vertex sets of a labeled edge family. -/
def forbiddenCliqueSets (n r k : ℕ) (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ S.powersetCard r ⊆ H)

theorem forbiddenCliqueSets_eq_empty_iff (n r k : ℕ) (H : Finset (Finset (Fin n))) :
    forbiddenCliqueSets n r k H = ∅ ↔ ¬ H.ContainsCompleteHypergraph r k := by
  constructor
  · intro hempty hcl
    obtain ⟨S, hcard, hcover⟩ := hcl
    have hmem : S ∈ forbiddenCliqueSets n r k H := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hcover⟩
    exact (Finset.eq_empty_iff_forall_notMem.mp hempty S) hmem
  · intro hfree
    apply Finset.eq_empty_of_forall_notMem
    intro S hS
    obtain ⟨hsize, hcover⟩ := Finset.mem_filter.mp hS
    exact hfree ⟨S, (Finset.mem_powersetCard.mp hsize).2, hcover⟩

/-- A fully executable finite extremal search. It enumerates the subfamilies
of the complete uniform family and rejects each family with a forbidden set. -/
def finiteCliqueSearch (n r k : ℕ) : ℕ :=
  let E := (Finset.univ : Finset (Fin n)).powersetCard r
  (E.powerset.filter (fun H ↦ forbiddenCliqueSets n r k H = ∅)).sup Finset.card

theorem finiteCliqueSearch_eq (n r k : ℕ) :
    finiteCliqueSearch n r k = Hypergraph.cliqueExtremalNumber n r k := by
  unfold finiteCliqueSearch Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply congrArg (fun A : Finset (Finset (Finset (Fin n))) ↦ A.sup Finset.card)
  ext H
  simp only [Finset.mem_filter, forbiddenCliqueSets_eq_empty_iff]

/-- A small evaluation of the executable search, checked by reduction. -/
theorem finiteCliqueSearch_four_three_four : finiteCliqueSearch 4 3 4 = 3 := by decide

end FleetHelpers
