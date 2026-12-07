import FleetHelpers.ArbitraryRootLinks

namespace FleetHelpers.SingleRootExtension

open Finset FleetHelpers.TwoColourCompletion FleetHelpers.ArbitraryRootLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Realize a three-uniform family and a graph as an actual one-root extension. -/
def extension (K L : Finset (Finset V)) : Finset (Finset (Enlarged V)) :=
  K.image old ∪ L.image (one false)

def triangleExcluded (K L : Finset (Finset V)) : Prop :=
  ∀ T ∈ K, ¬T.powersetCard 2 ⊆ L

theorem old_iff (K L : Finset (Finset V)) (S : Finset V) :
    old S ∈ extension K L ↔ S ∈ K := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨T, ht, eq⟩ := mem_image.mp h
      have e : T = S := by simpa using congrArg oldPart eq
      exact e ▸ ht
    · obtain ⟨P, _, eq⟩ := mem_image.mp h
      exact (pointAbsent false S (eq ▸ (pointInOne false false P).2 rfl)).elim
  · exact fun h => mem_union_left _ (mem_image.mpr ⟨S, h, rfl⟩)

theorem link_iff (K L : Finset (Finset V)) (d : Bool) (P : Finset V) :
    one d P ∈ extension K L ↔ d = false ∧ P ∈ L := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨T, _, eq⟩ := mem_image.mp h
      exact (pointAbsent d T (eq.symm ▸ (pointInOne d d P).2 rfl)).elim
    · obtain ⟨Q, hQ, eq⟩ := mem_image.mp h
      have e : Q = P := by simpa using congrArg oldPart eq
      exact ⟨(pointInOne d false Q).mp (eq.symm ▸ (pointInOne d d P).2 rfl), e ▸ hQ⟩
  · rintro ⟨rfl, h⟩
    exact mem_union_right _ (mem_image.mpr ⟨P, h, rfl⟩)

theorem no_double (K L : Finset (Finset V)) (v : V) : two v ∉ extension K L := by
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨T, _, eq⟩ := mem_image.mp h
    exact pointAbsent true T (eq.symm ▸ pointInTwo true v)
  · obtain ⟨P, _, eq⟩ := mem_image.mp h
    cases (pointInOne true false P).mp (eq.symm ▸ pointInTwo true v)

theorem free_iff (K L : Finset (Finset V)) (u : K.IsUniform 3)
    (safe : ¬K.ContainsCompleteHypergraph 3 4) :
    ¬(extension K L).ContainsCompleteHypergraph 3 4 ↔ triangleExcluded K L := by
  constructor
  · intro clean T hT incl
    apply clean
    exact tetrahedronAtRoot _ false T (u T hT) ((old_iff K L T).2 hT)
      (fun P hp => (link_iff K L false P).2 ⟨rfl, incl hp⟩)
  · intro mixed
    apply free_of_fibres K (∅ : Finset V) (fun _ => L) _ safe
    · intro T hT
      have ht := (old_iff K L T).1 hT
      exact mem_filter.mpr ⟨ht, fun _ => mixed T ht⟩
    · exact fun d P h => ((link_iff K L d P).1 h).2
    · exact fun v h => (no_double K L v h).elim
    · intro P hp
      obtain ⟨sub, size⟩ := mem_powersetCard.mp hp
      have eq : P = ∅ := Subset.antisymm sub (empty_subset P)
      simp [eq] at size

/-- Every physically addable missing old triple forces all three of its pairs
into the new link exactly when restoring that triple would create a tetrahedron. -/
theorem restoringOld_iff (K L : Finset (Finset V)) (T : Finset V)
    (u : K.IsUniform 3) (h3 : T.card = 3) (mixed : triangleExcluded K L)
    (safe : ¬(insert T K).ContainsCompleteHypergraph 3 4) :
    (extension (insert T K) L).ContainsCompleteHypergraph 3 4 ↔ T.powersetCard 2 ⊆ L := by
  classical
  constructor
  · intro bad
    by_contra missing
    apply ((free_iff (insert T K) L ?_ safe).2 ?_) bad
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact h3
      · exact u A hA
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact missing
      · exact mixed A hA
  · intro allPairs
    exact tetrahedronAtRoot _ false T h3 ((old_iff _ _ _).2 (mem_insert_self T K))
      (fun P hp => (link_iff _ _ _ _).2 ⟨rfl, allPairs hp⟩)

/-- A missing graph pair is blocked exactly by an old triple whose other
two pairs already lie in the link. This yields the local saturation test. -/
theorem restoringPair_iff (K L : Finset (Finset V)) (P : Finset V)
    (u : K.IsUniform 3) (safe : ¬K.ContainsCompleteHypergraph 3 4)
    (mixed : triangleExcluded K L) :
    (extension K (insert P L)).ContainsCompleteHypergraph 3 4 ↔
      ∃ T ∈ K, P ∈ T.powersetCard 2 ∧ ∀ Q ∈ T.powersetCard 2, Q ≠ P → Q ∈ L := by
  classical
  constructor
  · intro bad
    by_contra none
    apply ((free_iff K (insert P L) u safe).2 ?_) bad
    intro T hT incl
    have other (Q : Finset V) (hQ : Q ∈ T.powersetCard 2) (ne : Q ≠ P) : Q ∈ L :=
      (mem_insert.mp (incl hQ)).resolve_left ne
    have hp : P ∈ T.powersetCard 2 := by
      by_contra hn
      exact mixed T hT (fun Q hQ => other Q hQ (fun eq => hn (eq ▸ hQ)))
    exact none ⟨T, hT, hp, other⟩
  · rintro ⟨T, hT, _, rest⟩
    apply tetrahedronAtRoot _ false T (u T hT) ((old_iff _ _ _).2 hT)
    intro Q hQ
    apply (link_iff _ _ _ _).2
    refine ⟨rfl, ?_⟩
    by_cases eq : Q = P
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert.mpr (Or.inr (rest Q hQ eq))

#print axioms old_iff
#print axioms link_iff
#print axioms no_double
#print axioms free_iff
#print axioms restoringOld_iff
#print axioms restoringPair_iff

end FleetHelpers.SingleRootExtension
