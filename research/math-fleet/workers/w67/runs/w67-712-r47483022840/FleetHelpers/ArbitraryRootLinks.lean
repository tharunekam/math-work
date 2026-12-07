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

/-- If the physically present old triples lie in the compatible core and the
two links never overlap on a pair of common neighbours, the whole labelled
family is tetrahedron-free. The statement allows arbitrary missing edges. -/
theorem free_of_fibres (K : Finset (Finset V)) (N : Finset V)
    (L : Bool → Finset (Finset V)) (H : Finset (Finset (Enlarged V)))
    (safe : ¬K.ContainsCompleteHypergraph 3 4)
    (ordinary : ∀ T, old T ∈ H → T ∈ compatible K L)
    (once : ∀ d P, one d P ∈ H → P ∈ L d)
    (twice : ∀ v, two v ∈ H → v ∈ N)
    (disjoint : ∀ P ∈ N.powersetCard 2, P ∈ L false → P ∉ L true) :
    ¬H.ContainsCompleteHypergraph 3 4 := by
  classical
  rintro ⟨Q, qsize, clique⟩
  let S := oldPart Q
  have counts := oldCard Q
  have edge (T : Finset V) (sub : T ⊆ S) (size : T.card = 3) :
      T ∈ compatible K L := by
    apply ordinary
    exact clique (mem_powersetCard.mpr ⟨oldSub sub, by simpa [old] using size⟩)
  have link (d : Bool) (root : point d ∈ Q) (P : Finset V) (hp : P ∈ S.powersetCard 2) :
      P ∈ L d := by
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hp
    apply once
    apply clique
    exact mem_powersetCard.mpr ⟨insert_subset root (oldSub sub), by
      rw [one, card_insert_of_notMem (pointAbsent _ _), old, card_map, size]⟩
  by_cases l : point false ∈ Q <;> by_cases r : point true ∈ Q
  · have h2 : S.card = 2 := by
      simp [offRoots, l, r, qsize] at counts
      change (oldPart Q).card = 2
      omega
    have incl : S ⊆ N := by
      intro v hv
      apply twice
      apply clique
      apply mem_powersetCard.mpr
      constructor
      · intro p hp
        rcases mem_insert.mp hp with eq | hp
        · exact eq ▸ l
        · rcases mem_insert.mp hp with eq | hp
          · exact eq ▸ r
          · have ev := mem_singleton.mp hp
            exact ev ▸ (mem_filter.mp hv).2
      · simp [two, point, oldVertex]
    have self : S ∈ S.powersetCard 2 := mem_powersetCard.mpr ⟨subset_rfl, h2⟩
    exact disjoint S (mem_powersetCard.mpr ⟨incl, h2⟩) (link false l S self) (link true r S self)
  · have h3 : S.card = 3 := by
      simp [offRoots, l, r, qsize] at counts
      change (oldPart Q).card = 3
      omega
    exact (mem_filter.mp (edge S subset_rfl h3)).2 false (fun P hp => link false l P hp)
  · have h3 : S.card = 3 := by
      simp [offRoots, l, r, qsize] at counts
      change (oldPart Q).card = 3
      omega
    exact (mem_filter.mp (edge S subset_rfl h3)).2 true (fun P hp => link true r P hp)
  · have h4 : S.card = 4 := by simpa [S, offRoots, l, r, qsize] using counts
    exact safe ⟨S, h4, fun T ht => (mem_filter.mp (edge T
      (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht).2)).1⟩

#print axioms tetrahedronAtRoot
#print axioms oldIn_subset_compatible
#print axioms oldIn_card_le
#print axioms free_of_fibres

end FleetHelpers.ArbitraryRootLinks
