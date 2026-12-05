import FleetHelpers.CensusInduction
import FleetHelpers.RegisteredPairFrontier
import FleetHelpers.RegistrationBasis
import FleetHelpers.PairClassificationCohort

namespace FleetHelpers.PredecessorGeometry

open FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks FleetHelpers.VertexLinks
open FleetHelpers.VertexDeletion FleetHelpers.LinkCertificate

/-- The exact five hypotheses accepted by a pair-cut predecessor row. -/
structure Admissible (n b total cap want m : Nat) : Prop where
  sum : (present (CoreDegreeFrontier.triples n).length b).length + want = total
  count : (present (CoreDegreeFrontier.pairs n).length m).length = want
  legal : CoreDegreeFrontier.Legal n b m
  single : CoreDegreeFrontier.MeetsMinimum n b want m
  pairwise : PairDegreeFrontier.MeetsPairs n b total cap m

private theorem bit_at {n : Nat} (P : Finset (Finset (Fin n))) (i : Nat)
    (hi : i < (pairRows n).length) :
    (pairMask P).testBit i = decide (pairAt n i ∈ P) := by
  unfold pairMask
  rw [encode_at _ _ i hi]
  simp [pairAt,hi]

private theorem legal_of_safe {n b : Nat} (basis : RegistrationBasis.Basis n)
    (P : Finset (Finset (Fin n))) (safe : ∀ E ∈ family n b, ¬ E.powersetCard 2 ⊆ P) :
    CoreDegreeFrontier.Legal n b (pairMask P) := by
  intro q hq
  obtain ⟨hE,coverage⟩ := RegistrationBasis.corners n b basis.2.2 q hq
  obtain ⟨e,he,hp⟩ : ∃ e ∈ (corner n q).powersetCard 2, e ∉ P := by
    by_contra! h
    exact safe _ hE h
  obtain ⟨i,hi,lt,eq⟩ := coverage e he
  exact ⟨i,hi,by simpa [pairRows] using lt,
    by rw [bit_at P i lt,eq]; simp [hp]⟩

private theorem link_subset {n : Nat} (basis : RegistrationBasis.Basis n)
    (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1)))) (π : Equiv.Perm (Fin n)) :
    relabel π (edgeLink v H) ⊆ (pairRows n).toFinset := by
  rw [basis.2.1]
  intro e he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    (relabel_uniform π _ 2 (link_uniform v H)) e he⟩

/-- A genuine maximum deletion yields the complete normalized mask premises,
including the necessary union-of-two-stars inequalities. -/
theorem admissible {n cap : Nat} (v : Fin ((n+1)+1)) (π : Equiv.Perm (Fin (n+1)))
    (H : Finset (Finset (Fin ((n+1)+1)))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (largest : ∀ w, (eraseVertex w H 3).card ≤ (eraseVertex v H 3).card)
    (b : Nat) (identified : relabel π (eraseVertex v H 3) = family (n+1) b)
    (basis : RegistrationBasis.Basis (n+1)) (triplesDistinct : (tripleRows (n+1)).Nodup)
    (cap_bound : Hypergraph.cliqueExtremalNumber n 3 4 ≤ cap) :
    Admissible (n+1) b H.card cap (edgeLink v H).card (pairMask (relabel π (edgeLink v H))) := by
  let P := relabel π (edgeLink v H)
  have old_card : (family (n+1) b).card = (present (CoreDegreeFrontier.triples (n+1)).length b).length := by
    simpa [family,tripleRows] using IncidenceDegree.filtered_selected_card
      (∅ : Finset (Fin (n+1))) (tripleRows (n+1)) triplesDistinct b (fun _ => True)
  have old : (present (CoreDegreeFrontier.triples (n+1)).length b).length = (eraseVertex v H 3).card :=
    old_card.symm.trans ((congrArg Finset.card identified).symm.trans (relabel_card π _))
  have encoded := encoded_card ∅ _ P (link_subset basis v H π) basis.1
  have cnt : (present (CoreDegreeFrontier.pairs (n+1)).length (pairMask P)).length =
      (edgeLink v H).card := by
    simpa only [pairRows,List.length_map,pairMask] using encoded.trans (relabel_card π _)
  have safe := relabel_safe π (eraseVertex v H 3) (edgeLink v H)
    (fun _ he => no_complete_link v H hf he)
  rw [identified] at safe
  refine ⟨?_,cnt,legal_of_safe basis P safe,?_,?_⟩
  · rw [old]
    exact card_decomposition v H hu
  · exact CanonicalDegreeCuts.degree_link_bound v π H hu largest b identified
      triplesDistinct basis.1 basis.2.1
  · exact RegisteredPairFrontier.meets_pairs v π H hu hf b identified triplesDistinct
      basis.1 basis.2.1 cap_bound

/-- An explicit positive link permutation lifts the original labelled family. -/
theorem lift_registered_link {n b a target : Nat} (basis : RegistrationBasis.Basis n)
    (H : Finset (Finset (Fin (n+1)))) (hu : H.IsUniform 3) (v : Fin (n+1))
    (π : Equiv.Perm (Fin n)) (identified : relabel π (eraseVertex v H 3) = family n b)
    (same : present (CoreDegreeFrontier.pairs n).length a =
      present (CoreDegreeFrontier.pairs n).length (pairMask (relabel π (edgeLink v H))))
    (e : Equiv.Perm (Fin (n+1)))
    (grow : relabel e (extend (family n b) (pairFamily n a)) = family (n+1) target) :
    ∃ σ : Equiv.Perm (Fin (n+1)), relabel σ H = family (n+1) target := by
  let P := relabel π (edgeLink v H)
  have agree : pairFamily n a = pairFamily n (pairMask P) := by
    unfold pairFamily selected
    simp only [pairRows,List.length_map]
    rw [show present (LinkGeometry.pairs n).length a =
      present (LinkGeometry.pairs n).length (pairMask P) from same]
  have eqP : pairFamily n a = P := agree.trans (selected_encode ∅ _ P (link_subset basis v H π))
  have reconstructs : extendAt v (eraseVertex v H 3) (edgeLink v H) = H := by
    simpa only [extendAt,relabel,Finset.map_eq_image,Fin.coe_succAboveEmb] using reconstruct v H hu
  refine ⟨(place v π).trans e,?_⟩
  change relabel (e ∘ place v π) H = _
  rw [← reconstructs,← relabel_comp,place_extend,identified]
  exact eqP ▸ grow

#print axioms admissible
#print axioms lift_registered_link
end FleetHelpers.PredecessorGeometry
