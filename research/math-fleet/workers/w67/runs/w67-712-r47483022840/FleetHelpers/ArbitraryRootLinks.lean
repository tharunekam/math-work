import FleetHelpers.TwoColourCompletion

namespace FleetHelpers.ArbitraryRootLinks

open Finset FleetHelpers.TwoColourCompletion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual graph link of a root on the old vertices. -/
def rootLink (H : Finset (Finset (Enlarged V))) (d : Bool) : Finset (Finset V) :=
  pairs.filter (fun P => one d P ∈ H)

/-- Old triples permitted by both given graph links. -/
def compatible (K : Finset (Finset V)) (L : Bool → Finset (Finset V)) : Finset (Finset V) :=
  K.filter (fun T => ∀ d, ¬ T.powersetCard 2 ⊆ L d)

def oldIn (K : Finset (Finset V)) (H : Finset (Finset (Enlarged V))) : Finset (Finset V) :=
  K.filter (fun T => old T ∈ H)

/-- A physical tetrahedron consists of an ordinary old triple and the three
rooted pairs of one colour. No prescription on the two-root star is needed. -/
theorem tetrahedronAtRoot (H : Finset (Finset (Enlarged V))) (d : Bool)
    (T : Finset V) (t3 : T.card = 3) (base : old T ∈ H)
    (cover : ∀ P ∈ T.powersetCard 2, one d P ∈ H) :
    H.ContainsCompleteHypergraph 3 4 := by
  classical
  refine ⟨one d T, ?_, ?_⟩
  · rw [one, card_insert_of_notMem (pointAbsent _ _), old, card_map, t3]
  · intro Y hY
    obtain ⟨sub, y3⟩ := mem_powersetCard.mp hY
    by_cases root : point d ∈ Y
    · have hm (v : V) : v ∈ oldPart Y ↔ oldVertex v ∈ Y := by
        change v ∈ univ.filter (fun j => oldVertex j ∈ Y) ↔ oldVertex v ∈ Y
        simp only [mem_filter, mem_univ, true_and]
      have incl : oldPart Y ⊆ T := by
        intro v hv
        have q := sub ((hm v).mp hv)
        simpa only [one, mem_insert, oldNePoint, false_or, oldMem] using q
      have num : offRoots Y = 1 := by
        cases d with
        | false =>
          have h : point true ∉ Y := by
            intro h
            cases (pointInOne true false T).mp (sub h)
          simp [offRoots, root, h]
        | true =>
          have h : point false ∉ Y := by
            intro h
            cases (pointInOne false true T).mp (sub h)
          simp [offRoots, root, h]
      have cnt := oldCard Y
      rw [num, y3] at cnt
      have size : (oldPart Y).card = 2 := by omega
      have rep : one d (oldPart Y) = Y := by
        ext x
        rcases x with b | v
        · change (point b ∈ one d (oldPart Y)) ↔ point b ∈ Y
          rw [pointInOne]
          constructor
          · intro eq
            subst b
            exact root
          · exact fun h => (pointInOne b d T).mp (sub h)
        · change (oldVertex v ∈ one d (oldPart Y)) ↔ oldVertex v ∈ Y
          simp only [one, mem_insert, oldNePoint, false_or, oldMem, hm]
      rw [← rep]
      exact cover _ (mem_powersetCard.mpr ⟨incl, size⟩)
    · have incl : Y ⊆ old T := by
        intro x hx
        exact (mem_insert.mp (sub hx)).resolve_left (fun eq => root (eq ▸ hx))
      have eq : Y = old T := eq_of_subset_of_card_le incl (by simpa [old, t3, y3])
      rw [eq]
      exact base

/-- The compatibility filter is an ordinary finite-family upper bound, with
the root links extracted from the same labelled tetrahedron-free family. -/
theorem oldIn_subset_compatible (K : Finset (Finset V)) (u : K.IsUniform 3)
    (H : Finset (Finset (Enlarged V))) (safe : ¬H.ContainsCompleteHypergraph 3 4) :
    oldIn K H ⊆ compatible K (rootLink H) := by
  intro T ht
  obtain ⟨hk, edge⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hk, ?_⟩
  intro d allPairs
  apply safe
  exact tetrahedronAtRoot H d T (u T hk) edge
    (fun P hp => (mem_filter.mp (allPairs hp)).2)

theorem oldIn_card_le (K : Finset (Finset V)) (u : K.IsUniform 3)
    (H : Finset (Finset (Enlarged V))) (safe : ¬H.ContainsCompleteHypergraph 3 4) :
    (oldIn K H).card ≤ (compatible K (rootLink H)).card :=
  card_le_card (oldIn_subset_compatible K u H safe)

#print axioms tetrahedronAtRoot
#print axioms oldIn_subset_compatible
#print axioms oldIn_card_le

end FleetHelpers.ArbitraryRootLinks
